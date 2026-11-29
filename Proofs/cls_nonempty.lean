import Khrapchenko.Statements
import Proofs.mem_inputs

open Khrapchenko

theorem Khrapchenko.cls_nonempty : Khrapchenko.cls_nonempty.Statement := by
  intro n p hn
  cases n with
  | zero => omega
  | succ k =>
    let t := List.replicate k false
    let b := p != parity t
    apply List.length_filter_pos_iff.mpr
    refine ⟨b :: t, (mem_inputs _ _).mpr (by simp [t]), ?_⟩
    simp only [parity, b]
    cases p <;> cases parity t <;> rfl
