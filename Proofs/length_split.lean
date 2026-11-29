import Khrapchenko.Statements

open Khrapchenko

theorem Khrapchenko.length_split : Khrapchenko.length_split.Statement := by
  intro p A
  induction A with
  | nil => rfl
  | cons a A ih =>
    cases hp : p a <;> simp [hp] <;> omega
