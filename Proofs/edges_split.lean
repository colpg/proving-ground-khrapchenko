import Khrapchenko.Statements

open Khrapchenko

theorem Khrapchenko.edges_split : Khrapchenko.edges_split.Statement := by
  intro p A B
  induction A with
  | nil => rfl
  | cons a A ih =>
    cases ha : p a <;> simp [ha, edges] <;> omega
