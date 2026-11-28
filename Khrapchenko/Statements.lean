import Khrapchenko.Defs

/-!
# One named statement per problem

A challenge, a cut's implication and a closing proof are all written from these names. Nothing
outside this goal's library ever handles the text of a statement.

The order below is the order of the proof: turning a bit over, adjacency, counting adjacent pairs,
one inequality on natural numbers, the bound for one formula by induction, the two halves of the
cube, and the root.
-/

open Khrapchenko

/-! ## Turning a bit over -/

/-- Turning a bit over keeps the length. -/
abbrev Khrapchenko.length_flip.Statement : Prop :=
  ∀ (i : Nat) (x : List Bool), (flip i x).length = x.length

/-- Turning bit `i` over changes what is read at `i`. -/
abbrev Khrapchenko.get_flip_self.Statement : Prop :=
  ∀ (i : Nat) (x : List Bool), i < x.length → (flip i x).getD i false = !(x.getD i false)

/-- Turning bit `i` over changes nothing that is read elsewhere. -/
abbrev Khrapchenko.get_flip_other.Statement : Prop :=
  ∀ (i j : Nat) (x : List Bool), i ≠ j → (flip i x).getD j false = x.getD j false

/-- Turning the same bit over twice gives the input back. -/
abbrev Khrapchenko.flip_flip.Statement : Prop :=
  ∀ (i : Nat) (x : List Bool), flip i (flip i x) = x

/-- Turning one bit of an input over changes its parity. -/
abbrev Khrapchenko.parity_flip.Statement : Prop :=
  ∀ (i : Nat) (x : List Bool), i < x.length → parity (flip i x) = !parity x

/-! ## Adjacency -/

/-- The test `adjb` decides `Adj`. -/
abbrev Khrapchenko.adjb_iff.Statement : Prop :=
  ∀ x y : List Bool, adjb x y = true ↔ Adj x y

/-- Adjacency goes both ways. -/
abbrev Khrapchenko.adj_symm.Statement : Prop :=
  ∀ x y : List Bool, Adj x y → Adj y x

/-- If a variable tells two adjacent inputs apart, they differ at that variable. -/
abbrev Khrapchenko.adj_var.Statement : Prop :=
  ∀ (i : Nat) (negated : Bool) (x y : List Bool), Adj x y →
    (Formula.var i negated).eval x ≠ (Formula.var i negated).eval y → y = flip i x

/-! ## Counting adjacent pairs -/

/-- In a list with no repetition, a test that at most one input can pass is passed at most once. -/
abbrev Khrapchenko.count_le_one.Statement : Prop :=
  ∀ (p : List Bool → Bool) (B : List (List Bool)), B.Nodup →
    (∀ b, b ∈ B → ∀ b', b' ∈ B → p b = true → p b' = true → b = b') → B.countP p ≤ 1

/-- If each input of `A` has at most one neighbour in `B`, there are at most `A.length` pairs. -/
abbrev Khrapchenko.edges_le_length.Statement : Prop :=
  ∀ A B : List (List Bool), B.Nodup →
    (∀ a, a ∈ A → ∀ b, b ∈ B → ∀ b', b' ∈ B → Adj a b → Adj a b' → b = b') → edges A B ≤ A.length

/-- Adding one input on the right adds its neighbours on the left. -/
abbrev Khrapchenko.edges_cons_right.Statement : Prop :=
  ∀ (A : List (List Bool)) (b : List Bool) (B : List (List Bool)),
    edges A (b :: B) = A.countP (fun a => adjb a b) + edges A B

/-- The count of adjacent pairs does not depend on which side is which. -/
abbrev Khrapchenko.edges_symm.Statement : Prop :=
  ∀ A B : List (List Bool), edges A B = edges B A

/-- Splitting the left side by a test splits the count. -/
abbrev Khrapchenko.edges_split.Statement : Prop :=
  ∀ (p : List Bool → Bool) (A B : List (List Bool)),
    edges A B = edges (A.filter p) B + edges (A.filter fun a => !p a) B

/-- Splitting a list by a test splits its length. -/
abbrev Khrapchenko.length_split.Statement : Prop :=
  ∀ (p : List Bool → Bool) (A : List (List Bool)),
    A.length = (A.filter p).length + (A.filter fun a => !p a).length

/-- If each input of `A` has at least `k` neighbours in `B`, there are at least `k * A.length` pairs. -/
abbrev Khrapchenko.edges_ge.Statement : Prop :=
  ∀ (k : Nat) (A B : List (List Bool)), (∀ a, a ∈ A → k ≤ B.countP (adjb a)) → k * A.length ≤ edges A B

/-! ## One inequality on natural numbers -/

/-- Four times a product is at most the square of the sum. -/
abbrev Khrapchenko.four_mul_le.Statement : Prop :=
  ∀ x y : Nat, 4 * (x * y) ≤ (x + y) * (x + y)

/-- The step of the induction: the bound on two parts gives the bound on the whole. -/
abbrev Khrapchenko.combine.Statement : Prop :=
  ∀ h₁ h₂ l₁ l₂ a₁ a₂ b : Nat, h₁ * h₁ ≤ l₁ * a₁ * b → h₂ * h₂ ≤ l₂ * a₂ * b →
    (h₁ + h₂) * (h₁ + h₂) ≤ (l₁ + l₂) * (a₁ + a₂) * b

/-- A common factor that is not zero can be taken out of both sides. -/
abbrev Khrapchenko.cancel.Statement : Prop :=
  ∀ n l a b : Nat, 0 < a → 0 < b → (n * a) * (n * b) ≤ l * a * b → n * n ≤ l

/-! ## The bound for one formula -/

/-- A single variable, negated or not, satisfies the bound. -/
abbrev Khrapchenko.leaf.Statement : Prop :=
  ∀ (i : Nat) (negated : Bool), Bound (Formula.var i negated)

/-- If two formulas satisfy the bound, so does their conjunction. -/
abbrev Khrapchenko.and_step.Statement : Prop :=
  ∀ F G : Formula, Bound F → Bound G → Bound (Formula.and F G)

/-- If two formulas satisfy the bound, so does their disjunction. -/
abbrev Khrapchenko.or_step.Statement : Prop :=
  ∀ F G : Formula, Bound F → Bound G → Bound (Formula.or F G)

/-- Khrapchenko's inequality: every formula satisfies the bound. -/
abbrev Khrapchenko.main.Statement : Prop :=
  ∀ F : Formula, Bound F

/-! ## The two halves of the cube -/

/-- `inputs n` holds exactly the inputs of `n` bits. -/
abbrev Khrapchenko.mem_inputs.Statement : Prop :=
  ∀ (n : Nat) (x : List Bool), x ∈ inputs n ↔ x.length = n

/-- `inputs n` repeats nothing. -/
abbrev Khrapchenko.nodup_inputs.Statement : Prop :=
  ∀ n : Nat, (inputs n).Nodup

/-- Turning each bit of an input over in turn gives inputs that are all different. -/
abbrev Khrapchenko.flips_nodup.Statement : Prop :=
  ∀ x : List Bool, ((List.range x.length).map fun i => flip i x).Nodup

/-- An input of `n` bits has at least `n` neighbours of the other parity. -/
abbrev Khrapchenko.neighbours.Statement : Prop :=
  ∀ (n : Nat) (p : Bool) (x : List Bool), x ∈ cls n p → n ≤ (cls n (!p)).countP (adjb x)

/-- Between the two parity classes of `n` bits there are at least `n` pairs for each input. -/
abbrev Khrapchenko.cube_edges.Statement : Prop :=
  ∀ (n : Nat) (p : Bool), n * (cls n p).length ≤ edges (cls n p) (cls n (!p))

/-- For `n` at least 1, each parity class of `n` bits holds an input. -/
abbrev Khrapchenko.cls_nonempty.Statement : Prop :=
  ∀ (n : Nat) (p : Bool), 0 < n → 0 < (cls n p).length

/-! ## The root -/

/-- Khrapchenko's bound: a formula that computes the parity of `n` bits has at least `n * n`
leaves. The root of this goal. -/
abbrev Khrapchenko.bound.Statement : Prop :=
  ∀ (n : Nat) (F : Formula), ComputesParity n F → n * n ≤ F.leaves
