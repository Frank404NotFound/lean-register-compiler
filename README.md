# Verified register compiler in Lean 4

Can a program read an uninitialized register? This project answers that question for a small register machine and proves that a compiler for integer expressions always produces safe code. A separate proof shows that the compiled program computes the right value.

[Source and proofs](RegisterCompiler.lean) · [Final project report](final-project-report.txt) · Frank Zhong, CS 292C

## A worked example

The compiler translates `x - (2 * 3)` into five instructions. The first operand of each arithmetic instruction is the destination.

```text
loadVar   r0, x
loadConst r1, 2
loadConst r2, 3
mul       r1, r1, r2
sub       r0, r0, r1
```

With `x = 10`, the multiplication writes `6` to `r1`. The subtraction then reads `10` and `6` before writing `4` back to `r0`.

Remove the first instruction and the checker rejects the program when given an empty set of initialized registers. If the caller guarantees that `r0` already holds a value, the same four instructions pass. The checker tracks which registers have values, regardless of what those values are.

## Build and check the proofs

Install [Elan](https://github.com/leanprover/elan) and Git, then run these commands from the repository root. The project pins Lean and Mathlib to version 4.33.1.

```sh
lake exe cache get Mathlib.Data.Finset.Insert
lake build
```

The first command downloads prebuilt Mathlib dependencies. The second checks the proofs and the [examples](RegisterCompiler.lean#L335) at the end of the module. To check the source file directly, run `lake env lean RegisterCompiler.lean`. These commands replace the course-specific build target mentioned in the original report.

## What Lean verifies

| Theorem | Guarantee |
| --- | --- |
| [`compile_correct`](RegisterCompiler.lean#L91) | From any initial state, compiled code succeeds, puts the expression's value in the destination, and preserves every lower-numbered register. |
| [`compile_passes_check`](RegisterCompiler.lean#L208) | The checker accepts compiled code from any starting set, including the empty set. |
| [`check_sound`](RegisterCompiler.lean#L177) | If the checker accepts a program, it runs successfully from any state that initializes the assumed registers. Every register in the returned set then holds a value. |
| [`check_rejects_iff_run_fails`](RegisterCompiler.lean#L299) | When the starting set lists exactly the initialized registers, rejection is equivalent to execution failure. |
| [`check_accepts_iff_run_succeeds_for_all`](RegisterCompiler.lean#L318) | A program passes exactly when it succeeds from **every** state satisfying the caller's guarantees. |

The machine uses mathematical integers, an unlimited supply of registers, and straight-line code. Variable lookup always succeeds. The only way execution can fail is by reading an uninitialized register.
