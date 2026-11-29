import Khrapchenko.Statements

open Khrapchenko

theorem Khrapchenko.four_mul_le : Khrapchenko.four_mul_le.Statement := by
  intro x y
  rcases Nat.le_total x y with h | h
  · obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le h
    grind
  · obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le h
    grind
