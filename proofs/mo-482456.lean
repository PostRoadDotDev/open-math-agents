import OMAStatements.S_mo_482456

namespace OMA.Mo482456

universe u

/-- `K × K` with the product ring structure and the weighted norm
`max (max ‖a‖ ‖b‖) ((n + 1) * ‖a - b‖)`. -/
def WP (K : Type u) (_n : ℕ) : Type u := K × K

variable {K : Type u} [NormedField K] [IsUltrametricDist K] {n : ℕ}

instance : CommRing (WP K n) := inferInstanceAs (CommRing (K × K))
instance : Algebra K (WP K n) := inferInstanceAs (Algebra K (K × K))

/-- The underlying pair. -/
def toP (x : WP K n) : K × K := x

lemma toP_add (x y : WP K n) : toP (x + y) = toP x + toP y := rfl
lemma toP_mul (x y : WP K n) : toP (x * y) = toP x * toP y := rfl
lemma toP_neg (x : WP K n) : toP (-x) = -toP x := rfl
lemma toP_zero : toP (0 : WP K n) = 0 := rfl
lemma toP_one : toP (1 : WP K n) = 1 := rfl
lemma toP_smul (c : K) (x : WP K n) : toP (c • x) = c • toP x := rfl
lemma toP_inj {x y : WP K n} (h : toP x = toP y) : x = y := h

/-- The weighted norm. -/
noncomputable def nrm (n : ℕ) (p : K × K) : ℝ :=
  max (max ‖p.1‖ ‖p.2‖) (((n : ℝ) + 1) * ‖p.1 - p.2‖)

lemma nrm_nonneg (p : K × K) : 0 ≤ nrm n p := by
  unfold nrm; positivity

lemma ultra (a b : K) : ‖a + b‖ ≤ max ‖a‖ ‖b‖ := IsUltrametricDist.norm_add_le_max a b

lemma le_nrm1 (p : K × K) : ‖p.1‖ ≤ nrm n p := le_trans (le_max_left _ _) (le_max_left _ _)
lemma le_nrm2 (p : K × K) : ‖p.2‖ ≤ nrm n p := le_trans (le_max_right _ _) (le_max_left _ _)
lemma le_nrm3 (p : K × K) : ((n : ℝ) + 1) * ‖p.1 - p.2‖ ≤ nrm n p := le_max_right _ _

lemma nrm_add_le_max (p q : K × K) : nrm n (p + q) ≤ max (nrm n p) (nrm n q) := by
  have hw : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have h3 : ‖(p + q).1 - (p + q).2‖ ≤ max ‖p.1 - p.2‖ ‖q.1 - q.2‖ := by
    have : (p + q).1 - (p + q).2 = (p.1 - p.2) + (q.1 - q.2) := by
      simp only [Prod.fst_add, Prod.snd_add]; ring
    rw [this]; exact ultra _ _
  refine max_le (max_le ?_ ?_) ?_
  · exact (ultra p.1 q.1).trans (max_le_max (le_nrm1 p) (le_nrm1 q))
  · exact (ultra p.2 q.2).trans (max_le_max (le_nrm2 p) (le_nrm2 q))
  · calc ((n : ℝ) + 1) * ‖(p + q).1 - (p + q).2‖
        ≤ ((n : ℝ) + 1) * max ‖p.1 - p.2‖ ‖q.1 - q.2‖ := mul_le_mul_of_nonneg_left h3 hw
      _ = max (((n : ℝ) + 1) * ‖p.1 - p.2‖) (((n : ℝ) + 1) * ‖q.1 - q.2‖) :=
          mul_max_of_nonneg _ _ hw
      _ ≤ max (nrm n p) (nrm n q) := max_le_max (le_nrm3 p) (le_nrm3 q)

lemma nrm_mul_le (p q : K × K) : nrm n (p * q) ≤ nrm n p * nrm n q := by
  unfold nrm
  have hw : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  set P := max (max ‖p.1‖ ‖p.2‖) (((n : ℝ) + 1) * ‖p.1 - p.2‖) with hP
  set Q := max (max ‖q.1‖ ‖q.2‖) (((n : ℝ) + 1) * ‖q.1 - q.2‖) with hQ
  have hp1 : ‖p.1‖ ≤ P := le_trans (le_max_left _ _) (le_max_left _ _)
  have hp2 : ‖p.2‖ ≤ P := le_trans (le_max_right _ _) (le_max_left _ _)
  have hp3 : ((n : ℝ) + 1) * ‖p.1 - p.2‖ ≤ P := le_max_right _ _
  have hq1 : ‖q.1‖ ≤ Q := le_trans (le_max_left _ _) (le_max_left _ _)
  have hq2 : ‖q.2‖ ≤ Q := le_trans (le_max_right _ _) (le_max_left _ _)
  have hq3 : ((n : ℝ) + 1) * ‖q.1 - q.2‖ ≤ Q := le_max_right _ _
  have hP0 : 0 ≤ P := le_trans (norm_nonneg _) hp1
  have hQ0 : 0 ≤ Q := le_trans (norm_nonneg _) hq1
  simp only [Prod.fst_mul, Prod.snd_mul]
  refine max_le (max_le ?_ ?_) ?_
  · rw [norm_mul]; exact mul_le_mul hp1 hq1 (norm_nonneg _) hP0
  · rw [norm_mul]; exact mul_le_mul hp2 hq2 (norm_nonneg _) hP0
  · have e : p.1 * q.1 - p.2 * q.2 = p.1 * (q.1 - q.2) + (p.1 - p.2) * q.2 := by ring
    rw [e]
    have := ultra (p.1 * (q.1 - q.2)) ((p.1 - p.2) * q.2)
    rw [norm_mul, norm_mul] at this
    have t1 : ((n : ℝ) + 1) * (‖p.1‖ * ‖q.1 - q.2‖) ≤ P * Q := by
      calc ((n : ℝ) + 1) * (‖p.1‖ * ‖q.1 - q.2‖) = ‖p.1‖ * (((n : ℝ) + 1) * ‖q.1 - q.2‖) := by ring
        _ ≤ P * Q := mul_le_mul hp1 hq3 (by positivity) hP0
    have t2 : ((n : ℝ) + 1) * (‖p.1 - p.2‖ * ‖q.2‖) ≤ P * Q := by
      calc ((n : ℝ) + 1) * (‖p.1 - p.2‖ * ‖q.2‖) = (((n : ℝ) + 1) * ‖p.1 - p.2‖) * ‖q.2‖ := by ring
        _ ≤ P * Q := mul_le_mul hp3 hq2 (norm_nonneg _) hP0
    calc ((n : ℝ) + 1) * ‖p.1 * (q.1 - q.2) + (p.1 - p.2) * q.2‖
        ≤ ((n : ℝ) + 1) * max (‖p.1‖ * ‖q.1 - q.2‖) (‖p.1 - p.2‖ * ‖q.2‖) :=
          mul_le_mul_of_nonneg_left this hw
      _ = max (((n : ℝ) + 1) * (‖p.1‖ * ‖q.1 - q.2‖)) (((n : ℝ) + 1) * (‖p.1 - p.2‖ * ‖q.2‖)) :=
          mul_max_of_nonneg _ _ hw
      _ ≤ P * Q := max_le t1 t2

noncomputable def agn (n : ℕ) : AddGroupNorm (WP K n) where
  toFun x := nrm n (toP x)
  map_zero' := by simp [toP_zero, nrm]
  add_le' x y := by
    rw [toP_add]
    exact (nrm_add_le_max _ _).trans (max_le_add_of_nonneg (nrm_nonneg _) (nrm_nonneg _))
  neg' x := by
    rw [toP_neg]; unfold nrm
    simp only [Prod.fst_neg, Prod.snd_neg, norm_neg]
    rw [show -(toP x).1 - -(toP x).2 = -((toP x).1 - (toP x).2) by ring, norm_neg]
  eq_zero_of_map_eq_zero' x h := by
    have h' : nrm n (toP x) = 0 := h
    unfold nrm at h'
    have h1 : ‖(toP x).1‖ = 0 := le_antisymm (h' ▸ le_trans (le_max_left _ _) (le_max_left _ _)) (norm_nonneg _)
    have h2 : ‖(toP x).2‖ = 0 := le_antisymm (h' ▸ le_trans (le_max_right _ _) (le_max_left _ _)) (norm_nonneg _)
    apply toP_inj
    rw [toP_zero]
    exact Prod.ext (norm_eq_zero.1 h1) (norm_eq_zero.1 h2)

noncomputable instance : NormedAddCommGroup (WP K n) := (agn n).toNormedAddCommGroup

lemma norm_def (x : WP K n) : ‖x‖ = nrm n (toP x) := rfl

noncomputable instance : NormedCommRing (WP K n) where
  __ := (inferInstance : NormedAddCommGroup (WP K n))
  __ := (inferInstance : CommRing (WP K n))
  norm_mul_le x y := by rw [norm_def, norm_def, norm_def, toP_mul]; exact nrm_mul_le _ _

instance : NormOneClass (WP K n) where
  norm_one := by
    rw [norm_def, toP_one]; unfold nrm; simp

noncomputable instance : NormedAlgebra K (WP K n) where
  norm_smul_le c x := by
    rw [norm_def, norm_def, toP_smul]; unfold nrm
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_mul]
    rw [show c * (toP x).1 - c * (toP x).2 = c * ((toP x).1 - (toP x).2) by ring, norm_mul]
    have hc := norm_nonneg c
    rw [mul_max_of_nonneg _ _ hc, mul_max_of_nonneg _ _ hc]
    apply le_of_eq; ring_nf

instance : IsUltrametricDist (WP K n) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => by
    rw [norm_def, norm_def, norm_def, toP_add]; exact nrm_add_le_max _ _


lemma toP_sub (x y : WP K n) : toP (x - y) = toP x - toP y := rfl

lemma nrm_le_sum (p : K × K) : nrm n p ≤ ((n : ℝ) + 1) * (‖p.1‖ + ‖p.2‖) := by
  unfold nrm
  have hw : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have h1 := norm_nonneg p.1
  have h2 := norm_nonneg p.2
  have h3 : ‖p.1 - p.2‖ ≤ ‖p.1‖ + ‖p.2‖ := norm_sub_le _ _
  refine max_le (max_le ?_ ?_) ?_ <;> nlinarith

instance [CompleteSpace K] : CompleteSpace (WP K n) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  have hl1 : LipschitzWith 1 (fun x : WP K n => (toP x).1) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, norm_def, toP_sub]
    exact le_nrm1 (n := n) (toP x - toP y)
  have hl2 : LipschitzWith 1 (fun x : WP K n => (toP x).2) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, norm_def, toP_sub]
    exact le_nrm2 (n := n) (toP x - toP y)
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (hl1.uniformContinuous.comp_cauchySeq hu)
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete (hl2.uniformContinuous.comp_cauchySeq hu)
  refine ⟨(show WP K n from ((a, b) : K × K)), ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have hA := tendsto_iff_dist_tendsto_zero.1 ha
  have hB := tendsto_iff_dist_tendsto_zero.1 hb
  have hsum := (hA.add hB).const_mul ((n : ℝ) + 1)
  rw [add_zero, mul_zero] at hsum
  refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_) hsum
  rw [dist_eq_norm, norm_def, toP_sub]
  refine (nrm_le_sum _).trans (le_of_eq ?_)
  simp only [Function.comp, dist_eq_norm, Prod.fst_sub, Prod.snd_sub]
  rfl

/-- The infinite product target, with sup norm. -/
abbrev Big (K : Type u) [NormedField K] [IsUltrametricDist K] : Type u :=
  lp (fun i : ℕ => WP K i) ⊤

instance : IsUltrametricDist (Big K) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun f g => by
    apply lp.norm_le_of_forall_le (le_max_of_le_left (norm_nonneg _))
    intro i
    rw [lp.coeFn_add, Pi.add_apply]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le_max (lp.norm_apply_le_norm ENNReal.top_ne_zero f i)
        (lp.norm_apply_le_norm ENNReal.top_ne_zero g i))

/-- Coordinate `i` of the embedding number `m`: the identity at `i = m`,
`(a, b) ↦ (a, a)` elsewhere. -/
def coord (m i : ℕ) (x : WP K 0) : WP K i :=
  if i = m then (toP x : K × K) else (((toP x).1, (toP x).1) : K × K)

lemma toP_coord (m i : ℕ) (x : WP K 0) :
    toP (coord m i x) = if i = m then toP x else ((toP x).1, (toP x).1) := by
  by_cases h : i = m
  · simp only [coord, h, if_true]; rfl
  · simp only [coord, h, if_false]; rfl

lemma norm_coord_le (m i : ℕ) (x : WP K 0) :
    ‖coord m i x‖ ≤ ((m : ℝ) + 1) * ‖x‖ := by
  have hw : (1 : ℝ) ≤ (m : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) m; linarith
  have hx : 0 ≤ ‖x‖ := norm_nonneg _
  rw [norm_def, norm_def, toP_coord]
  split_ifs with h
  · subst h
    unfold nrm
    simp only [Nat.cast_zero, zero_add, one_mul]
    have a1 := norm_nonneg (toP x).1
    have a2 := norm_nonneg (toP x).2
    have a3 := norm_nonneg ((toP x).1 - (toP x).2)
    refine max_le (max_le ?_ ?_) ?_
    · nlinarith [le_max_left (max ‖(toP x).1‖ ‖(toP x).2‖) ‖(toP x).1 - (toP x).2‖,
        le_max_left ‖(toP x).1‖ ‖(toP x).2‖]
    · nlinarith [le_max_left (max ‖(toP x).1‖ ‖(toP x).2‖) ‖(toP x).1 - (toP x).2‖,
        le_max_right ‖(toP x).1‖ ‖(toP x).2‖]
    · have := le_max_right (max ‖(toP x).1‖ ‖(toP x).2‖) ‖(toP x).1 - (toP x).2‖
      nlinarith
  · have hl : nrm i (((toP x).1, (toP x).1) : K × K) = ‖(toP x).1‖ := by
      unfold nrm; simp
    rw [hl]
    have h1 : ‖(toP x).1‖ ≤ nrm 0 (toP x) := le_nrm1 _
    have h0 : 0 ≤ nrm 0 (toP x) := nrm_nonneg _
    nlinarith

lemma mem_coord (m : ℕ) (x : WP K 0) : Memℓp (fun i => coord m i x) ⊤ := by
  apply memℓp_infty_iff.2
  refine ⟨((m : ℝ) + 1) * ‖x‖, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact norm_coord_le m i x

/-- The algebra map number `m` into the big product. -/
noncomputable def G (m : ℕ) : WP K 0 →ₐ[K] Big K where
  toFun x := ⟨fun i => coord m i x, mem_coord m x⟩
  map_one' := by
    apply lp.ext; funext i
    show coord m i 1 = (1 : Big K) i
    rw [lp.infty_coeFn_one]
    apply toP_inj; rw [toP_coord]; split_ifs <;> rfl
  map_mul' x y := by
    apply lp.ext; funext i
    show coord m i (x * y) = (_ : Big K) i
    rw [lp.infty_coeFn_mul]
    apply toP_inj; simp only [Pi.mul_apply]; rw [toP_mul, toP_coord, toP_coord, toP_coord]
    split_ifs
    · rfl
    · rw [toP_mul]; rfl
  map_zero' := by
    apply lp.ext; funext i
    show coord m i 0 = (0 : Big K) i
    rw [lp.coeFn_zero]
    apply toP_inj; rw [toP_coord]; split_ifs <;> rfl
  map_add' x y := by
    apply lp.ext; funext i
    show coord m i (x + y) = (_ : Big K) i
    rw [lp.coeFn_add]
    apply toP_inj; simp only [Pi.add_apply]; rw [toP_add, toP_coord, toP_coord, toP_coord]
    split_ifs
    · rfl
    · rw [toP_add]; rfl
  commutes' c := by
    apply lp.ext; funext i
    show coord m i (algebraMap K (WP K 0) c) = (algebraMap K (Big K) c : Big K) i
    apply toP_inj; rw [toP_coord]; split_ifs <;> rfl

lemma G_bound (m : ℕ) (x : WP K 0) : ‖G m x‖ ≤ ((m : ℝ) + 1) * ‖x‖ :=
  lp.norm_le_of_forall_le (by positivity) (fun i => norm_coord_le m i x)

/-- The idempotent `(1, 0)`. -/
def e : WP K 0 := ((1 : K), (0 : K))

lemma norm_e : ‖(e : WP K 0)‖ = 1 := by
  rw [norm_def]; unfold nrm; simp [e, toP]

lemma G_e (m : ℕ) : ((m : ℝ) + 1) ≤ ‖G m (e : WP K 0)‖ := by
  have := lp.norm_apply_le_norm ENNReal.top_ne_zero (G m (e : WP K 0)) m
  refine le_trans ?_ this
  show ((m : ℝ) + 1) ≤ ‖coord m m (e : WP K 0)‖
  rw [norm_def, toP_coord, if_pos rfl]; unfold nrm; simp [e, toP]

end OMA.Mo482456

open OMA.Mo482456 CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_482456.main := by
  intro K _ _ _ hcol
  let A : OMA.S_mo_482456.BanachAlg K := ⟨WP K 0⟩
  let D : OMA.S_mo_482456.BanachAlg K := ⟨Big K⟩
  let g : ℕ → (A ⟶ D) := fun m => ⟨G m, (m : ℝ) + 1, by positivity, fun x => G_bound m x⟩
  have : HasCoproduct (fun _ : ℕ => A) := inferInstance
  let ι : ℕ → (A ⟶ ∐ (fun _ : ℕ => A)) := fun n => Sigma.ι (fun _ : ℕ => A) n
  have hι : ∀ n, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖(ι n).1 x‖ ≤ C * ‖x‖ := fun n => (ι n).2
  choose C hC0 hC using hι
  let mm : ℕ → ℕ := fun n => ⌈(n : ℝ) * C n⌉₊
  let u : (∐ (fun _ : ℕ => A)) ⟶ D := Sigma.desc (fun n => g (mm n))
  obtain ⟨Cu, hCu0, hCu⟩ := u.2
  obtain ⟨n, hn⟩ := exists_nat_gt Cu
  have key : ι n ≫ u = g (mm n) := Sigma.ι_desc _ n
  have hval : u.1 ((ι n).1 (e : WP K 0)) = G (mm n) (e : WP K 0) := by
    have := congrArg (fun f : A ⟶ D => f.1 (e : WP K 0)) key
    exact this
  have h1 : ((mm n : ℝ) + 1) ≤ ‖G (mm n) (e : WP K 0)‖ := G_e (mm n)
  have he : ‖(e : WP K 0)‖ = 1 := norm_e
  have h2 : ‖u.1 ((ι n).1 (e : WP K 0))‖ ≤ Cu * (C n * ‖(e : WP K 0)‖) := by
    calc ‖u.1 ((ι n).1 (e : WP K 0))‖ ≤ Cu * ‖(ι n).1 (e : WP K 0)‖ := hCu _
      _ ≤ Cu * (C n * ‖(e : WP K 0)‖) := mul_le_mul_of_nonneg_left (hC n _) hCu0
  have h2' : ‖G (mm n) (e : WP K 0)‖ ≤ Cu * C n := by
    have := h2
    rw [hval] at this
    rw [he, mul_one] at this
    exact this
  have h3 : (n : ℝ) * C n ≤ mm n := Nat.le_ceil _
  have h4 : Cu * C n ≤ (n : ℝ) * C n := mul_le_mul_of_nonneg_right hn.le (hC0 n)
  linarith
