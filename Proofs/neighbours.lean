import Khrapchenko.Statements
import Proofs.adjb_iff
import Proofs.flips_nodup
import Proofs.length_flip
import Proofs.mem_inputs
import Proofs.parity_flip

open Khrapchenko

theorem Khrapchenko.neighbours : Khrapchenko.neighbours.Statement := by
  intro n p x hx
  have hx' : x ∈ inputs n ∧ parity x = p := by simpa [cls] using hx
  have hlen := (mem_inputs n x).mp hx'.1
  let ys := (List.range x.length).map (fun i => flip i x)
  have sub : ys ⊆ (cls n (!p)).filter (adjb x) := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
    have hi' := List.mem_range.mp hi
    apply List.mem_filter.mpr
    constructor
    · change flip i x ∈ (inputs n).filter _
      apply List.mem_filter.mpr
      exact ⟨(mem_inputs n _).mpr ((length_flip i x).trans hlen),
        by simp [parity_flip i x hi', hx'.2]⟩
    · exact (adjb_iff x _).mpr ⟨i, hi', rfl⟩
  have bound := (flips_nodup x).length_le_of_subset sub
  simpa [ys, List.countP_eq_length_filter, hlen] using bound
