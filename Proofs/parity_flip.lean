import Khrapchenko.Statements

open Khrapchenko

theorem Khrapchenko.parity_flip : Khrapchenko.parity_flip.Statement := by
  intro i x
  induction x generalizing i with
  | nil => simp
  | cons b bs ih =>
    cases i with
    | zero =>
      intro _
      simp only [flip, parity]
      cases b <;> cases parity bs <;> rfl
    | succ j =>
      intro hj
      have ht := ih j (Nat.lt_of_succ_lt_succ hj)
      simp only [flip, parity, ht]
      cases b <;> cases parity bs <;> rfl
