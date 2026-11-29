import Khrapchenko.Statements

open Khrapchenko

theorem Khrapchenko.get_flip_self : Khrapchenko.get_flip_self.Statement := by
  intro i x
  induction x generalizing i with
  | nil => simp
  | cons b bs ih =>
    cases i with
    | zero => intro _; rfl
    | succ j =>
      intro hj
      exact ih j (Nat.lt_of_succ_lt_succ hj)
