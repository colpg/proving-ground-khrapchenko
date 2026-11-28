/-!
# The goal's own library: definitions

Every statement of this goal is read against this file and Lean's core library, and against
nothing else. So this file is the whole of what a person has to read to know what a problem says.

Conventions, because they are what a prover asks first:

* An input is a list of bits. A variable past the end of the list reads `false`, so every
  definition is total and no statement needs a side condition about lengths unless it says so.
* `flip i x` turns bit `i` of `x` over. Past the end of `x` it changes nothing.
* `inputs n` lists every input of `n` bits once. `cls n p` are those whose parity is `p`.
-/

namespace Khrapchenko

/-- A De Morgan formula: and, or, and variables that may be negated. -/
inductive Formula where
  | var (i : Nat) (negated : Bool)
  | and (f g : Formula)
  | or (f g : Formula)

namespace Formula

/-- The value of a formula on an input. A variable past the end of the input reads `false`. -/
def eval : Formula → List Bool → Bool
  | var i negated, x => x.getD i false != negated
  | and f g, x => f.eval x && g.eval x
  | or f g, x => f.eval x || g.eval x

/-- The number of leaves, which is the size of a formula. -/
def leaves : Formula → Nat
  | var _ _ => 1
  | and f g => f.leaves + g.leaves
  | or f g => f.leaves + g.leaves

end Formula

/-- Whether an odd number of the bits are true. -/
def parity : List Bool → Bool
  | [] => false
  | b :: bs => b != parity bs

/-- `F` computes parity on every input of `n` bits. -/
def ComputesParity (n : Nat) (F : Formula) : Prop :=
  ∀ x : List Bool, x.length = n → F.eval x = parity x

/-- The input `x` with bit `i` turned over. Past the end of `x`, nothing changes. -/
def flip : Nat → List Bool → List Bool
  | _, [] => []
  | 0, b :: bs => (!b) :: bs
  | i + 1, b :: bs => b :: flip i bs

/-- `y` is `x` with exactly one of its bits turned over. -/
def Adj (x y : List Bool) : Prop := ∃ i, i < x.length ∧ y = flip i x

/-- `Adj` as a test, so that it can be counted with. -/
def adjb (x y : List Bool) : Bool := (List.range x.length).any fun i => y == flip i x

/-- The number of pairs `(a, b)`, with `a` from `A` and `b` from `B`, in which `b` is `a` with one
bit turned over. Each list is counted with its repetitions. -/
def edges : List (List Bool) → List (List Bool) → Nat
  | [], _ => 0
  | a :: A, B => B.countP (adjb a) + edges A B

/-- Khrapchenko's inequality for one formula: for any inputs `A` on which `F` is false and any
inputs `B` on which it is true, neither list repeating an input, the square of the number of
adjacent pairs is at most the number of leaves times the two sizes. -/
def Bound (F : Formula) : Prop :=
  ∀ A B : List (List Bool), A.Nodup → B.Nodup →
    (∀ a, a ∈ A → F.eval a = false) → (∀ b, b ∈ B → F.eval b = true) →
    edges A B * edges A B ≤ F.leaves * A.length * B.length

/-- Every input of `n` bits, once each. -/
def inputs : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (inputs n).map (fun x => false :: x) ++ (inputs n).map (fun x => true :: x)

/-- The inputs of `n` bits whose parity is `p`. -/
def cls (n : Nat) (p : Bool) : List (List Bool) := (inputs n).filter fun x => parity x == p

-- Checks that the definitions say what they should.
example : parity [true, false, true, true] = true := by decide
example : flip 1 [true, false, true] = [true, true, true] := by decide
example : flip 5 [true, false] = [true, false] := by decide
example : adjb [true, false] [true, true] = true := by decide
example : adjb [true, false] [false, true] = false := by decide
example : adjb [true, false] [true, false] = false := by decide
example : (inputs 3).length = 8 := by decide
example : edges (cls 3 false) (cls 3 true) = 12 := by decide
example : (Formula.or (.and (.var 0 false) (.var 1 true)) (.and (.var 0 true) (.var 1 false))).eval [true, false]
    = parity [true, false] := by decide

end Khrapchenko
