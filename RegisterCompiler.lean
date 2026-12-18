/-
  # Verifying a Register Compiler and Initialization Checker

  A straight-line register machine for integer expressions, with explicit
  failure on reads of uninitialized registers.
-/

import Mathlib.Data.Finset.Insert

set_option autoImplicit false

namespace RegisterCompiler

abbrev Var := String
abbrev Env := Var → Int

inductive BinOp where
  | add
  | sub
  | mul
deriving Repr

def BinOp.eval : BinOp → Int → Int → Int
  | .add, left, right => left + right
  | .sub, left, right => left - right
  | .mul, left, right => left * right

inductive Exp where
  | int : Int → Exp
  | var : Var → Exp
  | binop : BinOp → Exp → Exp → Exp

def Exp.eval (env : Env) : Exp → Int
  | .int value => value
  | .var name => env name
  | .binop op left right => op.eval (left.eval env) (right.eval env)

abbrev Reg := Nat
abbrev RegState := Reg → Option Int

inductive Instr where
  | loadConst : (dest : Reg) → (value : Int) → Instr
  | loadVar : (dest : Reg) → (name : Var) → Instr
  | binop : (op : BinOp) → (dest left right : Reg) → Instr
deriving Repr

def RegState.write (state : RegState) (dest : Reg) (value : Int) : RegState :=
  fun r => if r = dest then some value else state r

def Instr.step (env : Env) (state : RegState) : Instr → Option RegState
  | .loadConst dest value => some (state.write dest value)
  | .loadVar dest name => some (state.write dest (env name))
  | .binop op dest left right =>
    -- Read both operands before writing, even when a source is also the destination.
    match state left, state right with
    | some a, some b => some (state.write dest (op.eval a b))
    | _, _ => none

def run (env : Env) : List Instr → RegState → Option RegState
  | [], state => some state
  | instr :: rest, state =>
    match instr.step env state with
    | none => none
    | some next => run env rest next

def compile : Exp → Reg → List Instr
  | .int value, dest => [.loadConst dest value]
  | .var name, dest => [.loadVar dest name]
  | .binop op left right, dest =>
    compile left dest ++ (compile right (dest + 1) ++ [.binop op dest dest (dest + 1)])

private theorem read_write_same (state : RegState) (dest : Reg) (value : Int) :
    state.write dest value dest = some value := by
  simp [RegState.write]

private theorem read_write_other (state : RegState) (dest : Reg) (value : Int) (r : Reg)
    (different : r ≠ dest) : state.write dest value r = state r := by
  simp [RegState.write, different]

theorem run_append (env : Env) (first second : List Instr) (state : RegState) :
    run env (first ++ second) state = (run env first state).bind (run env second) := by
  induction first generalizing state with
  | nil => rfl
  | cons instr rest ih =>
    simp only [List.cons_append, run]
    cases instr.step env state with
    | none => rfl
    | some next => exact ih next

/-- Compiled code succeeds from any register state and preserves every register below `dest`. -/
theorem compile_correct (expr : Exp) (env : Env) (dest : Reg) (state : RegState) :
    ∃ final, run env (compile expr dest) state = some final ∧
      final dest = some (expr.eval env) ∧
      ∀ r, r < dest → final r = state r := by
  induction expr generalizing dest state with
  | int value =>
    refine ⟨state.write dest value, rfl, read_write_same state dest value, ?_⟩
    intro r below
    exact read_write_other state dest value r (Nat.ne_of_lt below)
  | var name =>
    refine ⟨state.write dest (env name), rfl, read_write_same state dest (env name), ?_⟩
    intro r below
    exact read_write_other state dest (env name) r (Nat.ne_of_lt below)
  | binop op left right ihLeft ihRight =>
    obtain ⟨afterLeft, leftRun, leftValue, leftPreserves⟩ := ihLeft dest state
    obtain ⟨afterRight, rightRun, rightValue, rightPreserves⟩ := ihRight (dest + 1) afterLeft
    -- The right-hand code starts at dest + 1, so its lower-register guarantee protects dest.
    have leftStill : afterRight dest = some (left.eval env) :=
      (rightPreserves dest (Nat.lt_succ_self dest)).trans leftValue
    let value := op.eval (left.eval env) (right.eval env)
    refine ⟨afterRight.write dest value, ?_, read_write_same afterRight dest value, ?_⟩
    · rw [compile, run_append, leftRun]
      change run env (compile right (dest + 1) ++ _) afterLeft = _
      rw [run_append, rightRun]
      simp [Option.bind, run, Instr.step, leftStill, rightValue, value]
    · intro r below
      calc
        afterRight.write dest value r = afterRight r :=
          read_write_other afterRight dest value r (Nat.ne_of_lt below)
        _ = afterLeft r := rightPreserves r (Nat.lt_trans below (Nat.lt_succ_self dest))
        _ = state r := leftPreserves r below

/- Initialization checking -/

def Instr.check (initialized : Finset Reg) : Instr → Option (Finset Reg)
  | .loadConst dest _ | .loadVar dest _ => some (insert dest initialized)
  | .binop _ dest left right =>
    if left ∈ initialized ∧ right ∈ initialized then some (insert dest initialized) else none

/-- Return the final set of initialized registers on acceptance. -/
def check : List Instr → Finset Reg → Option (Finset Reg)
  | [], initialized => some initialized
  | instr :: rest, initialized =>
    match instr.check initialized with
    | none => none
    | some next => check rest next

/-- Every register the checker considers initialized has a runtime value. -/
def Covers (initialized : Finset Reg) (state : RegState) : Prop :=
  ∀ r ∈ initialized, ∃ value, state r = some value

private theorem covers_write {initialized : Finset Reg} {state : RegState}
    (covered : Covers initialized state) (dest : Reg) (value : Int) :
    Covers (insert dest initialized) (state.write dest value) := by
  intro r member
  by_cases same : r = dest
  · subst r
    exact ⟨value, read_write_same state dest value⟩
  · have already : r ∈ initialized := (Finset.mem_insert.mp member).resolve_left same
    rw [read_write_other state dest value r same]
    exact covered r already

private theorem step_sound (instr : Instr) (env : Env)
    {initialized checked : Finset Reg} {state : RegState}
    (accepted : instr.check initialized = some checked) (covered : Covers initialized state) :
    ∃ next, instr.step env state = some next ∧ Covers checked next := by
  cases instr with
  | loadConst dest value =>
    simp only [Instr.check, Option.some.injEq] at accepted
    subst checked
    exact ⟨state.write dest value, rfl, covers_write covered dest value⟩
  | loadVar dest name =>
    simp only [Instr.check, Option.some.injEq] at accepted
    subst checked
    exact ⟨state.write dest (env name), rfl, covers_write covered dest (env name)⟩
  | binop op dest left right =>
    by_cases reads : left ∈ initialized ∧ right ∈ initialized
    · simp only [Instr.check, if_pos reads, Option.some.injEq] at accepted
      subst checked
      obtain ⟨a, leftRead⟩ := covered left reads.1
      obtain ⟨b, rightRead⟩ := covered right reads.2
      refine ⟨state.write dest (op.eval a b), ?_, covers_write covered dest (op.eval a b)⟩
      simp [Instr.step, leftRead, rightRead]
    · simp [Instr.check, reads] at accepted

/-- An accepted program succeeds from every state that covers the assumed initialized set. -/
theorem check_sound (program : List Instr) (env : Env)
    {initialized checked : Finset Reg} {state : RegState}
    (accepted : check program initialized = some checked) (covered : Covers initialized state) :
    ∃ final, run env program state = some final ∧ Covers checked final := by
  induction program generalizing initialized state with
  | nil =>
    simp only [check, Option.some.injEq] at accepted
    subst checked
    exact ⟨state, rfl, covered⟩
  | cons instr rest ih =>
    cases stepChecked : instr.check initialized with
    | none => simp [check, stepChecked] at accepted
    | some next =>
      obtain ⟨after, stepped, coveredNext⟩ := step_sound instr env stepChecked covered
      have restAccepted : check rest next = some checked := by
        simpa only [check, stepChecked] using accepted
      obtain ⟨final, finished, finalCovered⟩ := ih restAccepted coveredNext
      exact ⟨final, by simp [run, stepped, finished], finalCovered⟩

theorem check_append (first second : List Instr) (initialized : Finset Reg) :
    check (first ++ second) initialized =
      (check first initialized).bind (check second) := by
  induction first generalizing initialized with
  | nil => rfl
  | cons instr rest ih =>
    simp only [List.cons_append, check]
    cases instr.check initialized with
    | none => rfl
    | some next => exact ih next

/-- Compiled code is accepted from any initial set, retaining its members and adding `dest`. -/
theorem compile_passes_check (expr : Exp) (dest : Reg) (initialized : Finset Reg) :
    ∃ checked, check (compile expr dest) initialized = some checked ∧
      initialized ⊆ checked ∧ dest ∈ checked := by
  induction expr generalizing dest initialized with
  | int value =>
    exact ⟨insert dest initialized, rfl, Finset.subset_insert dest initialized,
      Finset.mem_insert_self dest initialized⟩
  | var name =>
    exact ⟨insert dest initialized, rfl, Finset.subset_insert dest initialized,
      Finset.mem_insert_self dest initialized⟩
  | binop op left right ihLeft ihRight =>
    obtain ⟨afterLeft, leftChecked, leftExtends, leftMember⟩ := ihLeft dest initialized
    obtain ⟨afterRight, rightChecked, rightExtends, rightMember⟩ := ihRight (dest + 1) afterLeft
    have leftStill : dest ∈ afterRight := rightExtends leftMember
    refine ⟨insert dest afterRight, ?_, ?_, Finset.mem_insert_self dest afterRight⟩
    · rw [compile, check_append, leftChecked]
      change check (compile right (dest + 1) ++ _) afterLeft = _
      rw [check_append, rightChecked]
      simp [Option.bind, check, Instr.check, leftStill, rightMember]
    · exact leftExtends.trans (rightExtends.trans (Finset.subset_insert dest afterRight))

theorem compile_passes_check_empty (expr : Exp) (dest : Reg) :
    ∃ checked, check (compile expr dest) ∅ = some checked := by
  obtain ⟨checked, accepted, _, _⟩ := compile_passes_check expr dest ∅
  exact ⟨checked, accepted⟩

/- Completeness for an exact initial set -/

/-- The set contains precisely the registers that hold runtime values. -/
def DescribesExactly (initialized : Finset Reg) (state : RegState) : Prop :=
  ∀ r, r ∈ initialized ↔ ∃ value, state r = some value

private theorem describes_write {initialized : Finset Reg} {state : RegState}
    (described : DescribesExactly initialized state) (dest : Reg) (value : Int) :
    DescribesExactly (insert dest initialized) (state.write dest value) := by
  intro r
  by_cases same : r = dest
  · subst r
    exact iff_of_true (Finset.mem_insert_self dest initialized)
      ⟨value, read_write_same state dest value⟩
  · rw [Finset.mem_insert, read_write_other state dest value r same]
    simpa only [same, false_or] using described r

private theorem step_complete (instr : Instr) (env : Env)
    {initialized : Finset Reg} {state next : RegState}
    (stepped : instr.step env state = some next) (described : DescribesExactly initialized state) :
    ∃ checked, instr.check initialized = some checked ∧ DescribesExactly checked next := by
  cases instr with
  | loadConst dest value =>
    simp only [Instr.step, Option.some.injEq] at stepped
    subst next
    exact ⟨insert dest initialized, rfl, describes_write described dest value⟩
  | loadVar dest name =>
    simp only [Instr.step, Option.some.injEq] at stepped
    subst next
    exact ⟨insert dest initialized, rfl, describes_write described dest (env name)⟩
  | binop op dest left right =>
    cases leftRead : state left with
    | none => simp [Instr.step, leftRead] at stepped
    | some a =>
      cases rightRead : state right with
      | none => simp [Instr.step, leftRead, rightRead] at stepped
      | some b =>
        simp only [Instr.step, leftRead, rightRead, Option.some.injEq] at stepped
        subst next
        have leftMember := (described left).mpr ⟨a, leftRead⟩
        have rightMember := (described right).mpr ⟨b, rightRead⟩
        exact ⟨insert dest initialized, by simp [Instr.check, leftMember, rightMember],
          describes_write described dest (op.eval a b)⟩

/-- From an exact initial set, a successful run has an accepting check and an exact final set. -/
theorem check_complete (program : List Instr) (env : Env)
    {initialized : Finset Reg} {state final : RegState}
    (finished : run env program state = some final)
    (described : DescribesExactly initialized state) :
    ∃ checked, check program initialized = some checked ∧ DescribesExactly checked final := by
  induction program generalizing initialized state with
  | nil =>
    simp only [run, Option.some.injEq] at finished
    subst final
    exact ⟨initialized, rfl, described⟩
  | cons instr rest ih =>
    cases stepped : instr.step env state with
    | none => simp [run, stepped] at finished
    | some next =>
      obtain ⟨checkedNext, accepted, describedNext⟩ := step_complete instr env stepped described
      have restFinished : run env rest next = some final := by
        simpa only [run, stepped] using finished
      obtain ⟨checked, restAccepted, describedFinal⟩ := ih restFinished describedNext
      exact ⟨checked, by simp [check, accepted, restAccepted], describedFinal⟩

theorem check_rejects_iff_run_fails (program : List Instr) (env : Env)
    {initialized : Finset Reg} {state : RegState}
    (described : DescribesExactly initialized state) :
    check program initialized = none ↔ run env program state = none := by
  constructor
  · intro rejected
    cases finished : run env program state with
    | none => rfl
    | some final =>
      obtain ⟨checked, accepted, _⟩ := check_complete program env finished described
      simp [rejected] at accepted
  · intro failed
    cases accepted : check program initialized with
    | none => rfl
    | some checked =>
      have covered : Covers initialized state := fun r member => (described r).mp member
      obtain ⟨final, finished, _⟩ := check_sound program env accepted covered
      simp [failed] at finished

theorem check_accepts_iff_run_succeeds_for_all (program : List Instr) (env : Env)
    (initialized : Finset Reg) :
    (∃ checked, check program initialized = some checked) ↔
      ∀ state, Covers initialized state → ∃ final, run env program state = some final := by
  constructor
  · rintro ⟨checked, accepted⟩ state covered
    obtain ⟨final, finished, _⟩ := check_sound program env accepted covered
    exact ⟨final, finished⟩
  · intro succeeds
    let state : RegState := fun r => if r ∈ initialized then some 0 else none
    have described : DescribesExactly initialized state := by
      intro r
      by_cases member : r ∈ initialized <;> simp [state, member]
    obtain ⟨final, finished⟩ := succeeds state (fun r member => (described r).mp member)
    obtain ⟨checked, accepted, _⟩ := check_complete program env finished described
    exact ⟨checked, accepted⟩

namespace Examples

def proposalExp : Exp := .binop .sub (.var "x") (.binop .mul (.int 2) (.int 3))

def proposalEnv : Env := fun name => if name = "x" then 10 else 0

def emptyState : RegState := fun _ => none

example : proposalExp.eval proposalEnv = 4 := rfl

example : compile proposalExp 0 =
    [.loadVar 0 "x", .loadConst 1 2, .loadConst 2 3, .binop .mul 1 1 2, .binop .sub 0 0 1] :=
  rfl

example : (run proposalEnv (compile proposalExp 0) emptyState).bind (fun final => final 0) =
    some 4 := rfl

-- The missing right operand stays missing even when it is the destination.
example : run proposalEnv [.loadConst 0 10, .binop .sub 1 0 1] emptyState = none := rfl

example : (check (compile proposalExp 0) ∅).isSome = true := by decide

-- Removing the load of x leaves r0 uninitialized at the final subtraction.
example : check (compile proposalExp 0).tail ∅ = none := by decide

example : check [.binop .sub 1 0 1] {0} = none := by decide

-- Hand-written code can start with inputs supplied by the caller.
example : check [.binop .add 1 2 3] {2, 3} = some (insert 1 {2, 3}) := by decide

example :
    (run proposalEnv [.binop .add 1 2 3] ((emptyState.write 2 (-3)).write 3 7)).bind
      (fun final => final 1) = some 4 := rfl

end Examples

end RegisterCompiler
