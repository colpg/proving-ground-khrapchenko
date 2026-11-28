import Khrapchenko.Statements
open Khrapchenko

theorem Khrapchenko.bound_by_cube (h1 : Khrapchenko.main.Statement) (h2 : Khrapchenko.cube_edges.Statement)
    (h3 : Khrapchenko.cls_nonempty.Statement) (h4 : Khrapchenko.nodup_inputs.Statement)
    (h5 : Khrapchenko.mem_inputs.Statement) (h6 : Khrapchenko.edges_symm.Statement)
    (h7 : Khrapchenko.cancel.Statement) : Khrapchenko.bound.Statement := by
  intro n F hF
  cases n with
  | zero => simp
  | succ m =>
    have hA : (cls (m + 1) false).Nodup := List.Nodup.sublist List.filter_sublist (h4 (m + 1))
    have hB : (cls (m + 1) true).Nodup := List.Nodup.sublist List.filter_sublist (h4 (m + 1))
    have hfalse : ∀ a, a ∈ cls (m + 1) false → F.eval a = false := by
      intro a ha
      have ⟨hin, hp⟩ := List.mem_filter.mp ha
      rw [hF a ((h5 (m + 1) a).mp hin)]
      simpa using hp
    have htrue : ∀ b, b ∈ cls (m + 1) true → F.eval b = true := by
      intro b hb
      have ⟨hin, hp⟩ := List.mem_filter.mp hb
      rw [hF b ((h5 (m + 1) b).mp hin)]
      simpa using hp
    have k := h1 F (cls (m + 1) false) (cls (m + 1) true) hA hB hfalse htrue
    have e1 : (m + 1) * (cls (m + 1) false).length ≤ edges (cls (m + 1) false) (cls (m + 1) true) :=
      h2 (m + 1) false
    have e2 : (m + 1) * (cls (m + 1) true).length ≤ edges (cls (m + 1) true) (cls (m + 1) false) :=
      h2 (m + 1) true
    rw [h6 (cls (m + 1) true) (cls (m + 1) false)] at e2
    exact h7 (m + 1) F.leaves _ _ (h3 (m + 1) false (by omega)) (h3 (m + 1) true (by omega))
      (Nat.le_trans (Nat.mul_le_mul e1 e2) k)
