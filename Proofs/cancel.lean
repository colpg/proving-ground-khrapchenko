import Khrapchenko.Statements

open Khrapchenko

theorem Khrapchenko.cancel : Khrapchenko.cancel.Statement := by
  intro n l a b ha hb h
  apply Nat.le_of_mul_le_mul_right (c := a) _ ha
  apply Nat.le_of_mul_le_mul_right (c := b) _ hb
  simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
