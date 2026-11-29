import Khrapchenko.Statements
import Proofs.combine
import Proofs.edges_split
import Proofs.length_split

open Khrapchenko

theorem Khrapchenko.and_step : Khrapchenko.and_step.Statement := by
  intro F G boundF boundG A B distinctA distinctB falseOnA trueOnB
  let failsF := fun a => !(F.eval a)
  have bothTrue (b) (hb : b ∈ B) : F.eval b = true ∧ G.eval b = true :=
    Bool.and_eq_true_iff.mp (trueOnB b hb)
  have firstBound := boundF (A.filter failsF) B (List.filter_sublist.nodup distinctA) distinctB
    (fun a ha => by simpa [failsF] using (List.mem_filter.mp ha).2)
    (fun b hb => (bothTrue b hb).1)
  have secondBound := boundG (A.filter fun a => !failsF a) B
    (List.filter_sublist.nodup distinctA) distinctB
    (fun a ha => by
      obtain ⟨inA, passes⟩ := List.mem_filter.mp ha
      have fTrue : F.eval a = true := by simpa [failsF] using passes
      simpa only [Formula.eval, fTrue, Bool.true_and] using falseOnA a inA)
    (fun b hb => (bothTrue b hb).2)
  rw [edges_split failsF A B, length_split failsF A, Formula.leaves]
  exact combine _ _ _ _ _ _ _ firstBound secondBound
