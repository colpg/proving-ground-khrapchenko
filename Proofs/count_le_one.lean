import Khrapchenko.Statements

open Khrapchenko

theorem Khrapchenko.count_le_one : Khrapchenko.count_le_one.Statement := by
  intro p B
  induction B with
  | nil => simp
  | cons a B ih =>
    intro hd hu
    obtain ⟨ha, hd'⟩ := List.nodup_cons.mp hd
    by_cases hp : p a = true
    · have hzero : B.countP p = 0 := List.countP_eq_zero.mpr (by
        intro b hb hpb
        have eq := hu a (by simp) b (List.mem_cons_of_mem _ hb) hp hpb
        exact ha (eq ▸ hb))
      simp [hp, hzero]
    · simpa [hp] using ih hd' (fun b hb c hc => hu b (List.mem_cons_of_mem a hb) c (List.mem_cons_of_mem a hc))
