import Khrapchenko.Statements
open Khrapchenko

-- @ length_flip :
theorem Khrapchenko.length_flip : Khrapchenko.length_flip.Statement := by
  intro i x
  induction x generalizing i with
  | nil => simp [flip]
  | cons b bs ih =>
    cases i with
    | zero => simp [flip]
    | succ i => simp [flip, ih]

-- @ get_flip_self :
theorem Khrapchenko.get_flip_self : Khrapchenko.get_flip_self.Statement := by
  intro i x
  induction x generalizing i with
  | nil => intro h; simp at h
  | cons b bs ih =>
    intro h
    cases i with
    | zero => simp [flip]
    | succ i =>
      have := ih i (by simpa using h)
      simpa [flip] using this

-- @ get_flip_other :
theorem Khrapchenko.get_flip_other : Khrapchenko.get_flip_other.Statement := by
  intro i j x
  induction x generalizing i j with
  | nil => intro _; simp [flip]
  | cons b bs ih =>
    intro h
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl h
      | succ j => simp [flip]
    | succ i =>
      cases j with
      | zero => simp [flip]
      | succ j =>
        have := ih i j (by omega)
        simpa [flip] using this

-- @ flip_flip :
theorem Khrapchenko.flip_flip : Khrapchenko.flip_flip.Statement := by
  intro i x
  induction x generalizing i with
  | nil => simp [flip]
  | cons b bs ih =>
    cases i with
    | zero => simp [flip]
    | succ i => simp [flip, ih]

-- @ parity_flip :
theorem Khrapchenko.parity_flip : Khrapchenko.parity_flip.Statement := by
  intro i x
  induction x generalizing i with
  | nil => intro h; simp at h
  | cons b bs ih =>
    intro h
    cases i with
    | zero =>
      simp only [flip, parity]
      generalize parity bs = q
      cases b <;> cases q <;> rfl
    | succ i =>
      have := ih i (by simpa using h)
      simp only [flip, parity, this]
      generalize parity bs = q
      cases b <;> cases q <;> rfl

-- @ adjb_iff :
theorem Khrapchenko.adjb_iff : Khrapchenko.adjb_iff.Statement := by
  intro x y
  simp [adjb, Adj, List.any_eq_true, List.mem_range]

-- @ adj_symm : length_flip flip_flip
theorem Khrapchenko.adj_symm : Khrapchenko.adj_symm.Statement := by
  intro x y ⟨i, hi, hy⟩
  refine ⟨i, ?_, ?_⟩
  · rw [hy, Khrapchenko.length_flip i x]; exact hi
  · rw [hy, Khrapchenko.flip_flip i x]

-- @ adj_var : get_flip_other
theorem Khrapchenko.adj_var : Khrapchenko.adj_var.Statement := by
  intro i negated x y ⟨j, _, hy⟩ hne
  by_cases hji : j = i
  · subst hji; exact hy
  · exfalso
    apply hne
    simp only [Formula.eval]
    rw [hy, Khrapchenko.get_flip_other j i x hji]

-- @ count_le_one :
theorem Khrapchenko.count_le_one : Khrapchenko.count_le_one.Statement := by
  intro p B
  induction B with
  | nil => intro _ _; simp
  | cons c cs ih =>
    intro hnd huniq
    have hnd' := List.nodup_cons.mp hnd
    rw [List.countP_cons]
    by_cases hc : p c = true
    · have hz : cs.countP p = 0 := by
        rw [List.countP_eq_zero]
        intro b hb hpb
        have e := huniq c List.mem_cons_self b (List.mem_cons_of_mem _ hb) hc hpb
        exact hnd'.1 (e ▸ hb)
      simp [hc, hz]
    · have := ih hnd'.2 (fun b hb b' hb' => huniq b (List.mem_cons_of_mem _ hb) b' (List.mem_cons_of_mem _ hb'))
      simpa [hc] using this

-- @ edges_le_length : count_le_one adjb_iff
theorem Khrapchenko.edges_le_length : Khrapchenko.edges_le_length.Statement := by
  intro A B hB
  induction A with
  | nil => intro _; simp [edges]
  | cons a A ih =>
    intro h
    have h1 : B.countP (adjb a) ≤ 1 := Khrapchenko.count_le_one (adjb a) B hB (fun b hb b' hb' pb pb' =>
      h a List.mem_cons_self b hb b' hb' ((Khrapchenko.adjb_iff a b).mp pb) ((Khrapchenko.adjb_iff a b').mp pb'))
    have h2 := ih (fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))
    simp only [edges, List.length_cons]
    omega

-- @ edges_cons_right :
theorem Khrapchenko.edges_cons_right : Khrapchenko.edges_cons_right.Statement := by
  intro A b B
  induction A with
  | nil => simp [edges]
  | cons a A ih =>
    simp only [edges, List.countP_cons, ih]
    split <;> omega

-- @ edges_symm : edges_cons_right adj_symm adjb_iff
theorem Khrapchenko.edges_symm : Khrapchenko.edges_symm.Statement := by
  intro A B
  have h0 : ∀ C : List (List Bool), edges C [] = 0 := by
    intro C
    induction C with
    | nil => rfl
    | cons c C ih => simp [edges, ih]
  have hsym : ∀ x y : List Bool, adjb x y = adjb y x := by
    intro x y
    rw [Bool.eq_iff_iff, Khrapchenko.adjb_iff x y, Khrapchenko.adjb_iff y x]
    exact ⟨Khrapchenko.adj_symm x y, Khrapchenko.adj_symm y x⟩
  induction A with
  | nil => simp [edges, h0]
  | cons a A ih =>
    have hfun : (fun b => adjb b a) = adjb a := by funext b; exact hsym b a
    rw [Khrapchenko.edges_cons_right B a A, hfun]
    simp only [edges, ih]

-- @ edges_split :
theorem Khrapchenko.edges_split : Khrapchenko.edges_split.Statement := by
  intro p A B
  induction A with
  | nil => simp [edges]
  | cons a A ih =>
    cases h : p a
    · simp only [List.filter_cons, h, edges, Bool.not_false, Bool.false_eq_true, ite_false, ite_true]
      omega
    · simp only [List.filter_cons, h, edges, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
      omega

-- @ length_split :
theorem Khrapchenko.length_split : Khrapchenko.length_split.Statement := by
  intro p A
  induction A with
  | nil => simp
  | cons a A ih =>
    cases h : p a
    · simp only [List.filter_cons, h, List.length_cons, Bool.not_false, Bool.false_eq_true, ite_false, ite_true]
      omega
    · simp only [List.filter_cons, h, List.length_cons, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
      omega

-- @ edges_ge :
theorem Khrapchenko.edges_ge : Khrapchenko.edges_ge.Statement := by
  intro k A B
  induction A with
  | nil => intro _; simp [edges]
  | cons a A ih =>
    intro h
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))
    simp only [edges, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

-- @ four_mul_le :
theorem Khrapchenko.four_mul_le : Khrapchenko.four_mul_le.Statement := by
  intro x y
  rcases Nat.le_total x y with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    grind
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    grind

-- @ combine : four_mul_le
theorem Khrapchenko.combine : Khrapchenko.combine.Statement := by
  intro h₁ h₂ l₁ l₂ a₁ a₂ b k₁ k₂
  have m : (h₁ * h₁) * (h₂ * h₂) ≤ (l₁ * a₁ * b) * (l₂ * a₂ * b) := Nat.mul_le_mul k₁ k₂
  have am := Khrapchenko.four_mul_le (l₁ * a₂ * b) (l₂ * a₁ * b)
  have sq : (2 * (h₁ * h₂)) * (2 * (h₁ * h₂)) ≤ (l₁ * a₂ * b + l₂ * a₁ * b) * (l₁ * a₂ * b + l₂ * a₁ * b) := by
    have e₁ : (2 * (h₁ * h₂)) * (2 * (h₁ * h₂)) = 4 * ((h₁ * h₁) * (h₂ * h₂)) := by grind
    have e₂ : (l₁ * a₁ * b) * (l₂ * a₂ * b) = (l₁ * a₂ * b) * (l₂ * a₁ * b) := by grind
    omega
  have cross : 2 * (h₁ * h₂) ≤ l₁ * a₂ * b + l₂ * a₁ * b := Nat.mul_self_le_mul_self_iff.mp sq
  have expand : (h₁ + h₂) * (h₁ + h₂) = h₁ * h₁ + h₂ * h₂ + 2 * (h₁ * h₂) := by grind
  have rhs : (l₁ + l₂) * (a₁ + a₂) * b = l₁ * a₁ * b + l₂ * a₂ * b + (l₁ * a₂ * b + l₂ * a₁ * b) := by grind
  omega

-- @ cancel :
theorem Khrapchenko.cancel : Khrapchenko.cancel.Statement := by
  intro n l a b ha hb h
  have e1 : (n * a) * (n * b) = (n * n) * (a * b) := by grind
  have e2 : l * a * b = l * (a * b) := by grind
  rw [e1, e2] at h
  exact Nat.le_of_mul_le_mul_right h (Nat.mul_pos ha hb)

-- @ leaf : adj_var edges_le_length edges_symm
theorem Khrapchenko.leaf : Khrapchenko.leaf.Statement := by
  intro i negated
  unfold Bound
  intro A B hA hB hfalse htrue
  have h1 : edges A B ≤ A.length := Khrapchenko.edges_le_length A B hB (by
    intro a ha b hb b' hb' hab hab'
    have e1 : b = flip i a := Khrapchenko.adj_var i negated a b hab (by rw [hfalse a ha, htrue b hb]; decide)
    have e2 : b' = flip i a := Khrapchenko.adj_var i negated a b' hab' (by rw [hfalse a ha, htrue b' hb']; decide)
    rw [e1, e2])
  have h2 : edges B A ≤ B.length := Khrapchenko.edges_le_length B A hA (by
    intro b hb a ha a' ha' hba hba'
    have e1 : a = flip i b := Khrapchenko.adj_var i negated b a hba (by rw [hfalse a ha, htrue b hb]; decide)
    have e2 : a' = flip i b := Khrapchenko.adj_var i negated b a' hba' (by rw [hfalse a' ha', htrue b hb]; decide)
    rw [e1, e2])
  rw [Khrapchenko.edges_symm B A] at h2
  simp only [Formula.leaves, Nat.one_mul]
  exact Nat.mul_le_mul h1 h2

-- @ and_step : edges_split length_split combine
theorem Khrapchenko.and_step : Khrapchenko.and_step.Statement := by
  intro F G hF hG
  unfold Bound at hF hG ⊢
  intro A B hA hB hfalse htrue
  let p : List Bool → Bool := fun a => !F.eval a
  have hA1 : (A.filter p).Nodup := List.Nodup.sublist List.filter_sublist hA
  have hA2 : (A.filter fun a => !p a).Nodup := List.Nodup.sublist List.filter_sublist hA
  have k1 := hF (A.filter p) B hA1 hB
    (by intro a ha; have := (List.mem_filter.mp ha).2; simpa [p] using this)
    (by intro b hb; have := htrue b hb; simp [Formula.eval] at this; exact this.1)
  have k2 := hG (A.filter fun a => !p a) B hA2 hB
    (by
      intro a ha
      have ⟨haA, hpa⟩ := List.mem_filter.mp ha
      have hf := hfalse a haA
      simp [p] at hpa
      simpa [Formula.eval, hpa] using hf)
    (by intro b hb; have := htrue b hb; simp [Formula.eval] at this; exact this.2)
  have es := Khrapchenko.edges_split p A B
  have ls := Khrapchenko.length_split p A
  have c := Khrapchenko.combine _ _ _ _ _ _ _ k1 k2
  simp only [Formula.leaves]
  rw [es, ls]
  exact c

-- @ or_step : edges_symm edges_split length_split combine
theorem Khrapchenko.or_step : Khrapchenko.or_step.Statement := by
  intro F G hF hG
  unfold Bound at hF hG ⊢
  intro A B hA hB hfalse htrue
  let q : List Bool → Bool := fun b => F.eval b
  have hB1 : (B.filter q).Nodup := List.Nodup.sublist List.filter_sublist hB
  have hB2 : (B.filter fun b => !q b).Nodup := List.Nodup.sublist List.filter_sublist hB
  have k1 := hF A (B.filter q) hA hB1
    (by intro a ha; have := hfalse a ha; simp [Formula.eval] at this; exact this.1)
    (by intro b hb; have := (List.mem_filter.mp hb).2; simpa [q] using this)
  have k2 := hG A (B.filter fun b => !q b) hA hB2
    (by intro a ha; have := hfalse a ha; simp [Formula.eval] at this; exact this.2)
    (by
      intro b hb
      have ⟨hbB, hqb⟩ := List.mem_filter.mp hb
      have ht := htrue b hbB
      simp [q] at hqb
      simpa [Formula.eval, hqb] using ht)
  have es : edges A B = edges A (B.filter q) + edges A (B.filter fun b => !q b) := by
    rw [Khrapchenko.edges_symm A B, Khrapchenko.edges_split q B A, Khrapchenko.edges_symm (B.filter q) A,
      Khrapchenko.edges_symm (B.filter fun b => !q b) A]
  have ls := Khrapchenko.length_split q B
  have c := Khrapchenko.combine (edges A (B.filter q)) (edges A (B.filter fun b => !q b)) F.leaves G.leaves
    (B.filter q).length (B.filter fun b => !q b).length A.length
    (by rw [Nat.mul_right_comm]; exact k1) (by rw [Nat.mul_right_comm]; exact k2)
  simp only [Formula.leaves]
  rw [es, ls, Nat.mul_right_comm]
  exact c

-- @cut main_by_induction : main <- leaf and_step or_step
theorem Khrapchenko.main_by_induction (h1 : Khrapchenko.leaf.Statement) (h2 : Khrapchenko.and_step.Statement)
    (h3 : Khrapchenko.or_step.Statement) : Khrapchenko.main.Statement := by
  intro F
  induction F with
  | var i negated => exact h1 i negated
  | and f g ihf ihg => exact h2 f g ihf ihg
  | or f g ihf ihg => exact h3 f g ihf ihg

-- @ mem_inputs :
theorem Khrapchenko.mem_inputs : Khrapchenko.mem_inputs.Statement := by
  intro n
  induction n with
  | zero => intro x; simp [inputs]
  | succ n ih =>
    intro x
    simp only [inputs, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) <;> simp [(ih y).mp hy]
    · intro hx
      cases x with
      | nil => simp at hx
      | cons b bs =>
        have hb : bs ∈ inputs n := (ih bs).mpr (by simpa using hx)
        cases b
        · exact Or.inl ⟨bs, hb, rfl⟩
        · exact Or.inr ⟨bs, hb, rfl⟩

-- @ nodup_inputs :
theorem Khrapchenko.nodup_inputs : Khrapchenko.nodup_inputs.Statement := by
  intro n
  induction n with
  | zero => simp [inputs]
  | succ n ih =>
    simp only [inputs]
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.Nodup, List.pairwise_map]
      exact List.Pairwise.imp (fun h h' => h (by injection h')) ih
    · rw [List.Nodup, List.pairwise_map]
      exact List.Pairwise.imp (fun h h' => h (by injection h')) ih
    · intro a ha b hb
      obtain ⟨a', _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨b', _, rfl⟩ := List.mem_map.mp hb
      simp

-- @ flips_nodup : get_flip_self get_flip_other
theorem Khrapchenko.flips_nodup : Khrapchenko.flips_nodup.Statement := by
  intro x
  rw [List.Nodup, List.pairwise_map]
  have hr : (List.range x.length).Pairwise (· ≠ ·) := List.nodup_range
  refine hr.imp_of_mem ?_
  intro i j hi _ hij heq
  have hi' : i < x.length := List.mem_range.mp hi
  have e1 := Khrapchenko.get_flip_self i x hi'
  have e2 := Khrapchenko.get_flip_other j i x (fun h => hij h.symm)
  rw [heq, e2] at e1
  cases h : x.getD i false <;> simp at e1

-- @ neighbours : flips_nodup parity_flip length_flip mem_inputs adjb_iff
theorem Khrapchenko.neighbours : Khrapchenko.neighbours.Statement := by
  intro n p x hx
  have ⟨hxin, hpar⟩ := List.mem_filter.mp hx
  have hlen : x.length = n := (Khrapchenko.mem_inputs n x).mp hxin
  have hp : parity x = p := by simpa using hpar
  have hL := Khrapchenko.flips_nodup x
  have hsub : ((List.range x.length).map fun i => flip i x) ⊆ (cls n (!p)).filter (adjb x) := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
    have hi' : i < x.length := List.mem_range.mp hi
    rw [List.mem_filter]
    refine ⟨?_, (Khrapchenko.adjb_iff x _).mpr ⟨i, hi', rfl⟩⟩
    rw [cls, List.mem_filter]
    refine ⟨(Khrapchenko.mem_inputs n _).mpr (by rw [Khrapchenko.length_flip i x, hlen]), ?_⟩
    rw [Khrapchenko.parity_flip i x hi', hp]
    simp
  have hle := hL.length_le_of_subset hsub
  rw [List.countP_eq_length_filter]
  simpa [hlen] using hle

-- @ cube_edges : neighbours edges_ge
theorem Khrapchenko.cube_edges : Khrapchenko.cube_edges.Statement := by
  intro n p
  exact Khrapchenko.edges_ge n (cls n p) (cls n (!p)) (fun a ha => Khrapchenko.neighbours n p a ha)

-- @ cls_nonempty : mem_inputs
theorem Khrapchenko.cls_nonempty : Khrapchenko.cls_nonempty.Statement := by
  intro n p hn
  have hrep : ∀ k, parity (List.replicate k false) = false := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, parity, ih]
  have hw : (p :: List.replicate (n - 1) false) ∈ cls n p := by
    rw [cls, List.mem_filter]
    refine ⟨(Khrapchenko.mem_inputs n _).mpr (by simp; omega), ?_⟩
    simp [parity, hrep]
  exact List.length_pos_of_mem hw

-- @cut bound_by_cube : bound <- main cube_edges cls_nonempty nodup_inputs mem_inputs edges_symm cancel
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

#print axioms Khrapchenko.combine
#print axioms Khrapchenko.or_step
#print axioms Khrapchenko.neighbours
#print axioms Khrapchenko.bound_by_cube
