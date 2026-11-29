import Khrapchenko.Statements
import Proofs.adj_var
import Proofs.edges_le_length
import Proofs.edges_symm

open Khrapchenko

theorem Khrapchenko.leaf : Khrapchenko.leaf.Statement := by
  intro i neg A B da db ha hb
  have one (X Y : List (List Bool)) (dy : Y.Nodup)
      (sep : ∀ a ∈ X, ∀ b ∈ Y, (Formula.var i neg).eval a ≠ (Formula.var i neg).eval b) :
      edges X Y ≤ X.length := by
    apply edges_le_length X Y dy
    intro a ax b by' c cy ab ac
    exact (adj_var i neg a b ab (sep a ax b by')).trans
      (adj_var i neg a c ac (sep a ax c cy)).symm
  have left := one A B db (fun a h b k => by rw [ha a h, hb b k]; decide)
  have right := one B A da (fun b h a k => by rw [hb b h, ha a k]; decide)
  rw [edges_symm B A] at right
  simpa [Formula.leaves] using Nat.mul_le_mul left right
