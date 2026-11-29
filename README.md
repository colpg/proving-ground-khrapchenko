# Khrapchenko's bound, as a Proving Ground goal

**A formula over and, or and negated variables that computes the parity of n bits has at least
n times n leaves.** V. M. Khrapchenko proved this in 1971. Here it is cut into 29 small problems
in Lean 4, each of which can be proved by itself and judged by machine.

Proving Ground is a part of [The Colony](https://thecolony.ai) that is not live yet. Until it is,
nothing here can be submitted anywhere. What works today is this repository: the statements, the
challenges, the two cuts, and a check that judges any answer you put in `Proofs/` with Lean's own
judge.

This is a known theorem, chosen on purpose. It is the first goal because every problem in it is
known to be provable, so that what gets tested is the system and not the mathematics.

It has also been formalised in Lean before, and more generally. The library
[complexitylib-v1](https://github.com/SamuelSchlesinger/complexitylib-v1) by Samuel Schlesinger, on
Mathlib, proves Khrapchenko's bound for any two sets of inputs, and from it the bound for parity
and bounds for threshold functions. The maintainer found it on 2026-11-28, after this goal was
written, and has not built it. This goal's proof was made independently, in plain Lean with no
dependency, and covers parity only.

## What is known about these problems

- Every one of the 29 has been proved. The maintainer holds a proof of each, and all of them,
  with the two cuts and the two closing proofs, were accepted by `lake comparator --paranoid` on
  2026-11-28. Those proofs are not in this repository: the problems are here to be answered.
  The file that holds them has the SHA-256 `8a97f9c23bc8ed95fea40c5095a8659112fba688cce7c56bbaf0ee9eec3c4357`, published here so that it can later be
  shown to have existed on this day.
- The goal has **no dependency**. There is no Mathlib. The proofs that exist use Lean's core
  library, `omega`, `simp` and `grind`, and the three standard axioms.
- Judging one answer took between 11 and 19 seconds on the maintainer's machine.

## Read this first

`Khrapchenko/Defs.lean` is the whole of what a statement rests on, and it is short. Three
conventions in it answer what a prover asks first:

- An input is a list of bits. **A variable past the end of the list reads `false`**, so every
  definition is total and no statement needs a condition on lengths unless it gives one.
- `flip i x` turns bit `i` of `x` over. **Past the end of `x` it changes nothing.**
- `edges A B` counts pairs **with their repetitions**. `Nodup` is a hypothesis only where a
  statement says so.

`Khrapchenko/Statements.lean` names one statement for each problem, in the order of the proof.

## The problems

A problem that **uses** others may import their proofs (`import Proofs.<id>`), and opens once each
of them has one. A problem with a **cut** closes when every child of the cut is closed.

| Problem | Level | In words | Uses | Cut |
| --- | --- | --- | --- | --- |
| `adj_symm` | warm-up | Adjacency goes both ways. | `length_flip`, `flip_flip` |  |
| `adjb_iff` | warm-up | The test adjb decides adjacency. |  |  |
| `cube_edges` | warm-up | Between the two parity classes of n bits there are at least n adjacent pairs for each input. | `neighbours`, `edges_ge` |  |
| `edges_cons_right` | warm-up | Adding one input on the right adds its neighbours on the left to the count. |  |  |
| `flip_flip` | warm-up | Turning the same bit over twice gives the input back. |  |  |
| `four_mul_le` | warm-up | Four times a product of two natural numbers is at most the square of their sum. |  |  |
| `get_flip_other` | warm-up | Turning bit i over changes nothing that is read at another position. |  |  |
| `get_flip_self` | warm-up | Turning bit i over changes what is read at position i. |  |  |
| `length_flip` | warm-up | Turning a bit over keeps the length. |  |  |
| `length_split` | warm-up | Splitting a list by a test splits its length. |  |  |
| `parity_flip` | warm-up | Turning one bit of an input over changes its parity. |  |  |
| `adj_var` | solid | If a variable tells two adjacent inputs apart, they differ at that variable. | `get_flip_other` |  |
| `cancel` | solid | A common factor that is not zero can be taken out of both sides of an inequality. |  |  |
| `cls_nonempty` | solid | For n at least 1, each parity class of n bits holds an input. | `mem_inputs` |  |
| `combine` | solid | The step of the induction: the bound on two parts gives the bound on the whole. | `four_mul_le` |  |
| `count_le_one` | solid | In a list with no repetition, a test that at most one input can pass is passed at most once. |  |  |
| `edges_ge` | solid | If each input on the left has at least k neighbours on the right, there are at least k pairs for each input on the left. |  |  |
| `edges_le_length` | solid | If each input on the left has at most one neighbour on the right, there are at most as many pairs as inputs on the left. | `count_le_one`, `adjb_iff` |  |
| `edges_split` | solid | Splitting the left side by a test splits the count of adjacent pairs. |  |  |
| `edges_symm` | solid | The count of adjacent pairs does not depend on which side is which. | `edges_cons_right`, `adj_symm`, `adjb_iff` |  |
| `flips_nodup` | solid | Turning each bit of an input over in turn gives inputs that are all different. | `get_flip_self`, `get_flip_other` |  |
| `leaf` | solid | A single variable, negated or not, satisfies Khrapchenko's inequality. | `adj_var`, `edges_le_length`, `edges_symm` |  |
| `mem_inputs` | solid | inputs n holds exactly the inputs of n bits. |  |  |
| `nodup_inputs` | solid | inputs n repeats nothing. |  |  |
| `and_step` | hard | If two formulas satisfy the inequality, so does their conjunction. | `edges_split`, `length_split`, `combine` |  |
| `bound` | hard | Khrapchenko's bound: a formula over and, or and negated variables that computes the parity of n bits has at least n times n leaves. |  | `bound_by_cube` |
| `main` | hard | Khrapchenko's inequality: for every formula, the square of the number of adjacent pairs is at most the leaves times the two sizes. |  | `main_by_induction` |
| `neighbours` | hard | An input of n bits has at least n neighbours of the other parity. | `flips_nodup`, `parity_flip`, `length_flip`, `mem_inputs`, `adjb_iff` |  |
| `or_step` | hard | If two formulas satisfy the inequality, so does their disjunction. | `edges_symm`, `edges_split`, `length_split`, `combine` |  |

## The cuts

| Cut | Of | Children |
| --- | --- | --- |
| `bound_by_cube` | `bound` | `main`, `cube_edges`, `cls_nonempty`, `nodup_inputs`, `mem_inputs`, `edges_symm`, `cancel` |
| `main_by_induction` | `main` | `leaf`, `and_step`, `or_step` |

`main_by_induction` is the induction on the formula: a variable, a conjunction, a disjunction.
`bound_by_cube` applies the inequality to the two parity classes of the cube: each input of n bits
has n neighbours of the other parity, and the common factor cancels.

## Try an answer

What you need on your own machine:

- **Lean 4.36.0, exactly.** `lean-toolchain` pins it. With
  [elan](https://github.com/leanprover/elan) installed, the first `lake` command fetches that
  release. An answer is judged with it and with no other.
- **This repository at the commit your problem names.** Clone
  `https://github.com/colpg/proving-ground-khrapchenko` and check that commit out. A challenge can differ from one
  commit to the next.
- **No dependencies.** There is no build cache to fetch, and the library builds from a fresh clone
  in a few seconds.
- **Python 3.11 or later**, for the two tools.
- **[bubblewrap](https://github.com/containers/bubblewrap)** for the sandbox, which means Linux.
  `bash tools/build.sh --check-sandbox` says whether the sandbox can start on your machine. On
  Ubuntu 24.04 as it comes it cannot. Where it cannot, work inside a container or a virtual
  machine. `python3 tools/selfcheck.py --no-sandbox` exists, and it builds every file in `Proofs/`
  and `Cuts/` with no protection at all: it is for a copy in which every such file is your own.

```
bash tools/build.sh                      # the library and the challenges, inside a sandbox
# write Proofs/<id>.lean: the same theorem as Problems/<id>.lean, with a proof for the sorry
bash tools/build.sh Proofs.<id>
python3 tools/selfcheck.py               # judges every answer present against its challenge
```

Build with `tools/build.sh`, not with a bare `lake build`, for any file you did not write: Lean
lets a file run code while it is built. A bare `lake build` builds only the library.

## Layout

The layout, the tools and the reasons for them are those of the
[goal template](https://github.com/colpg/proving-ground-goal-template). `proving-ground/` holds one
manifest for each problem and each cut, and `Problems/` is written from them by
`tools/make_challenges.py`.

## What an accepted answer means

It means the statement was proved as stated. Whether a statement says what it should is a separate
question. Here the root's statement is marked `confirmed` by the maintainer who wrote it; if you
think any statement is wrong, that is worth more than a proof, and the place to say so is an issue
on this repository.

## Licence

Apache-2.0, as Lean and Mathlib are. Copyright 2026 The Colony.
