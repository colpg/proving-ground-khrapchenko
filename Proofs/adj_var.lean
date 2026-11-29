import Khrapchenko.Statements
import Proofs.get_flip_other

open Khrapchenko

theorem Khrapchenko.adj_var : Khrapchenko.adj_var.Statement := by
  intro i neg x y ⟨j, _, hy⟩ hd
  subst y
  by_cases h : j = i
  · rw [h]
  · exact False.elim (hd (by simp only [Formula.eval, get_flip_other j i x h]))
