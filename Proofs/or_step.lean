import Khrapchenko.Statements
import Proofs.combine
import Proofs.edges_split
import Proofs.edges_symm
import Proofs.length_split

open Khrapchenko

theorem Khrapchenko.or_step : Khrapchenko.or_step.Statement := by
  intro F G hF hG A B dA dB hA hB
  let P := F.eval
  let Q := fun x => !P x
  have ha (x) (hx : x ∈ A) : (F.eval x || G.eval x) = false := hA x hx
  have hb (x) (hx : x ∈ B) : (F.eval x || G.eval x) = true := hB x hx
  have l := hF A (B.filter P) dA (dB.sublist List.filter_sublist)
    (fun x hx => (Bool.or_eq_false_iff.mp (ha x hx)).1)
    (fun x hx => (List.mem_filter.mp hx).2)
  have r := hG A (B.filter Q) dA (dB.sublist List.filter_sublist)
    (fun x hx => (Bool.or_eq_false_iff.mp (ha x hx)).2)
    (fun x hx => by
      obtain ⟨hmem, hq⟩ := List.mem_filter.mp hx
      have hf : F.eval x = false := by simpa [Q, P] using hq
      simpa [hf] using hb x hmem)
  rw [edges_symm A (B.filter P)] at l
  rw [edges_symm A (B.filter Q)] at r
  rw [Nat.mul_right_comm F.leaves A.length] at l
  rw [Nat.mul_right_comm G.leaves A.length] at r
  have h := combine _ _ _ _ _ _ _ l r
  change edges A B * edges A B ≤ (F.leaves + G.leaves) * A.length * B.length
  rw [edges_symm A B, edges_split P B A, length_split P B]
  simpa only [Nat.mul_right_comm] using h
