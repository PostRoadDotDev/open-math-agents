import OMAStatements.S_mo_135769

namespace OMA.Mo135769

open MeasureTheory
open scoped ENNReal

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Conjugate sign `conj z / ‖z‖` (zero at zero). -/
noncomputable def sgnc (z : 𝕜) : 𝕜 := (starRingEnd 𝕜) z / (‖z‖ : 𝕜)

lemma norm_sgnc_le (z : 𝕜) : ‖sgnc z‖ ≤ 1 := by
  unfold sgnc
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [norm_div, RCLike.norm_conj, RCLike.norm_ofReal, abs_norm,
      div_self (norm_ne_zero_iff.2 hz)]

lemma mul_sgnc (z : 𝕜) : z * sgnc z = (‖z‖ : 𝕜) := by
  unfold sgnc
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have hn : (‖z‖ : 𝕜) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz
    rw [mul_div_assoc', RCLike.mul_conj, div_eq_iff hn]
    ring

lemma measurable_sgnc : Measurable (sgnc : 𝕜 → 𝕜) := by
  unfold sgnc
  exact (RCLike.continuous_conj.measurable).div
    (RCLike.continuous_ofReal.measurable.comp measurable_norm)

lemma ae_norm_le_norm {α : Type*} [MeasurableSpace α] {μ : Measure α} (F : Lp 𝕜 ∞ μ) :
    ∀ᵐ x ∂μ, ‖F x‖ ≤ ‖F‖ := by
  filter_upwards [ae_le_eLpNormEssSup (f := (F : α → 𝕜)) (μ := μ)] with x hx
  rw [Lp.norm_def, eLpNorm_exponent_top]
  have hfin : eLpNormEssSup F μ ≠ ⊤ := by
    rw [← eLpNorm_exponent_top]; exact Lp.eLpNorm_ne_top F
  have := ENNReal.toReal_mono hfin hx
  simpa using this


/-- The re-part estimate behind the duality: pointwise, `Re (g · sgnc q) ≥ ‖g‖ - 2 ‖g - q‖`. -/
lemma re_mul_sgnc_ge (g q : 𝕜) : ‖g‖ - 2 * ‖g - q‖ ≤ RCLike.re (g * sgnc q) := by
  have h1 : g * sgnc q = (‖q‖ : 𝕜) + (g - q) * sgnc q := by
    rw [← mul_sgnc q]; ring
  have h2 : RCLike.re (g * sgnc q) = ‖q‖ + RCLike.re ((g - q) * sgnc q) := by
    rw [h1, map_add, RCLike.ofReal_re]
  have h3 : -‖g - q‖ ≤ RCLike.re ((g - q) * sgnc q) := by
    have := RCLike.abs_re_le_norm ((g - q) * sgnc q)
    have h4 : ‖(g - q) * sgnc q‖ ≤ ‖g - q‖ := by
      rw [norm_mul]
      calc ‖g - q‖ * ‖sgnc q‖ ≤ ‖g - q‖ * 1 := by gcongr; exact norm_sgnc_le q
        _ = ‖g - q‖ := mul_one _
    have := neg_abs_le (RCLike.re ((g - q) * sgnc q))
    linarith
  have h5 : ‖g‖ ≤ ‖q‖ + ‖g - q‖ := by
    calc ‖g‖ = ‖q + (g - q)‖ := by ring_nf
      _ ≤ ‖q‖ + ‖g - q‖ := norm_add_le _ _
  linarith

end OMA.Mo135769

open OMA.Mo135769 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_135769.main := by
  intro d 𝕜 _ K T _ hT
  -- the balls and the countable dense families
  let B : ℕ → Set (Fin d → ℝ) := fun R => Metric.closedBall 0 (R : ℝ)
  have hB : ∀ R, MeasurableSet (B R) := fun R => measurableSet_closedBall
  have hsep : ∀ R : ℕ, ∃ Q : Set (Lp 𝕜 1 ((volume : Measure (Fin d → ℝ)).restrict (B R))),
      Q.Countable ∧ Dense Q := by
    intro R
    have : Fact ((1 : ENNReal) ≠ ⊤) := ⟨ENNReal.one_ne_top⟩
    exact TopologicalSpace.exists_countable_dense _
  choose Q hQc hQd using hsep
  -- the test functions
  let fq : ∀ R : ℕ, Lp 𝕜 1 ((volume : Measure (Fin d → ℝ)).restrict (B R)) →
      (Fin d → ℝ) → 𝕜 := fun R q => (B R).indicator (fun y => sgnc (q y))
  have hfq_le : ∀ R q y, ‖fq R q y‖ ≤ 1 := by
    intro R q y
    by_cases hy : y ∈ B R
    · simp only [fq, Set.indicator_of_mem hy]; exact norm_sgnc_le _
    · simp [fq, hy]
  have hmem : ∀ R q, MemLp (fq R q) ⊤ (volume : Measure (Fin d → ℝ)) := by
    intro R q
    refine memLp_top_of_bound ?_ 1 (ae_of_all _ (hfq_le R q))
    exact (aestronglyMeasurable_indicator_iff (hB R)).2
      (((measurable_sgnc (𝕜 := 𝕜)).comp_aemeasurable
        (Lp.aestronglyMeasurable q).aemeasurable).aestronglyMeasurable)
  let F : ∀ R q, Lp 𝕜 ⊤ (volume : Measure (Fin d → ℝ)) := fun R q => (hmem R q).toLp (fq R q)
  have hFnorm : ∀ R q, ‖F R q‖ ≤ 1 := by
    intro R q
    rw [Lp.norm_def, eLpNorm_exponent_top]
    apply ENNReal.toReal_le_of_le_ofReal zero_le_one
    apply eLpNormEssSup_le_of_ae_bound
    filter_upwards [MemLp.coeFn_toLp (hmem R q)] with y hy
    rw [hy]; exact hfq_le R q y
  -- the constant function one
  have hone : MemLp (fun _ : Fin d → ℝ => (1 : 𝕜)) ⊤ (volume : Measure (Fin d → ℝ)) :=
    memLp_top_const 1
  have h1 : ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)), Integrable (fun y => K (x, y)) volume := by
    filter_upwards [hT (hone.toLp _)] with x hx
    refine hx.1.congr ?_
    filter_upwards [MemLp.coeFn_toLp hone] with y hy
    rw [hy, mul_one]
  have h2 : ∀ R : ℕ, ∀ q : Q R, ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)),
      ‖∫ y, K (x, y) * fq R q y‖ ≤ ‖T‖ := by
    intro R q
    filter_upwards [hT (F R q), ae_norm_le_norm (T (F R q))] with x hx1 hx2
    have heq : ∫ y, K (x, y) * (F R q) y = ∫ y, K (x, y) * fq R q y := by
      apply integral_congr_ae
      filter_upwards [MemLp.coeFn_toLp (hmem R q)] with y hy
      rw [hy]
    rw [← heq, ← hx1.2]
    calc ‖(T (F R q)) x‖ ≤ ‖T (F R q)‖ := hx2
      _ ≤ ‖T‖ * ‖F R q‖ := T.le_opNorm _
      _ ≤ ‖T‖ * 1 := by gcongr; exact hFnorm R q
      _ = ‖T‖ := mul_one _
  have h2' : ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)), ∀ R : ℕ, ∀ q : Q R,
      ‖∫ y, K (x, y) * fq R q y‖ ≤ ‖T‖ := by
    rw [ae_all_iff]
    intro R
    have : Countable (Q R) := (hQc R).to_subtype
    rw [ae_all_iff]
    exact h2 R
  filter_upwards [h1, h2'] with x hx1 hx2
  set g : (Fin d → ℝ) → 𝕜 := fun y => K (x, y) with hg_def
  have hR : ∀ R : ℕ, ∫⁻ y in B R, ‖g y‖ₑ ≤ ENNReal.ofReal ‖T‖ := by
    intro R
    have hgR : Integrable g ((volume : Measure (Fin d → ℝ)).restrict (B R)) := hx1.restrict
    rw [← ofReal_integral_norm_eq_lintegral_enorm hgR]
    apply ENNReal.ofReal_le_ofReal
    apply le_of_forall_pos_le_add
    intro ε hε
    set gL : Lp 𝕜 1 ((volume : Measure (Fin d → ℝ)).restrict (B R)) := hgR.toL1 g
    obtain ⟨q, hqQ, hq⟩ := (hQd R).exists_dist_lt gL (by positivity : 0 < ε / 2)
    have hqi : Integrable (fun y => q y) ((volume : Measure (Fin d → ℝ)).restrict (B R)) :=
      L1.integrable_coeFn q
    have hdist : dist gL q = ∫ y in B R, ‖g y - q y‖ := by
      rw [dist_eq_norm, L1.norm_eq_integral_norm]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub gL q, Integrable.coeFn_toL1 hgR] with y h1 h2
      rw [h1, Pi.sub_apply, h2]
    have hI : ∫ y, K (x, y) * fq R q y = ∫ y in B R, g y * sgnc (q y) := by
      rw [← integral_indicator (hB R)]
      congr 1
      ext y
      by_cases hy : y ∈ B R
      · simp [fq, g, hy]
      · simp [fq, g, hy]
    have hIb : ‖∫ y in B R, g y * sgnc (q y)‖ ≤ ‖T‖ := hI ▸ hx2 R ⟨q, hqQ⟩
    have hsm : AEStronglyMeasurable (fun y => sgnc (q y))
        ((volume : Measure (Fin d → ℝ)).restrict (B R)) :=
      ((measurable_sgnc (𝕜 := 𝕜)).comp_aemeasurable
        (Lp.aestronglyMeasurable q).aemeasurable).aestronglyMeasurable
    have hprod : Integrable (fun y => g y * sgnc (q y))
        ((volume : Measure (Fin d → ℝ)).restrict (B R)) :=
      hgR.mul_bdd hsm (ae_of_all _ (fun y => norm_sgnc_le _))
    have hre : RCLike.re (∫ y in B R, g y * sgnc (q y)) =
        ∫ y in B R, RCLike.re (g y * sgnc (q y)) := (integral_re hprod).symm
    have hint2 : Integrable (fun y => ‖g y‖ - 2 * ‖g y - q y‖)
        ((volume : Measure (Fin d → ℝ)).restrict (B R)) :=
      hgR.norm.sub ((hgR.sub hqi).norm.const_mul 2)
    have hlow : ∫ y in B R, (‖g y‖ - 2 * ‖g y - q y‖) ≤
        ∫ y in B R, RCLike.re (g y * sgnc (q y)) :=
      integral_mono hint2 hprod.re (fun y => re_mul_sgnc_ge _ _)
    have hupper : ∫ y in B R, RCLike.re (g y * sgnc (q y)) ≤ ‖T‖ := by
      rw [← hre]; exact (RCLike.re_le_norm _).trans hIb
    have hn2 : Integrable (fun y => 2 * ‖g y - q y‖)
        ((volume : Measure (Fin d → ℝ)).restrict (B R)) :=
      (hgR.sub hqi).norm.const_mul 2
    have hsplit : ∫ y in B R, (‖g y‖ - 2 * ‖g y - q y‖) =
        (∫ y in B R, ‖g y‖) - 2 * ∫ y in B R, ‖g y - q y‖ := by
      rw [integral_sub hgR.norm hn2, integral_const_mul]
    rw [hsplit, ← hdist] at hlow
    linarith
  -- monotone convergence over the balls
  have hmono : Monotone (fun R : ℕ => (B R).indicator (fun y => ‖g y‖ₑ)) := by
    intro R S hRS y
    apply Set.indicator_le_indicator_of_subset
    · exact Metric.closedBall_subset_closedBall (by exact_mod_cast hRS)
    · exact fun _ => by positivity
  have hlim : ∀ y, ⨆ R : ℕ, (B R).indicator (fun y => ‖g y‖ₑ) y = ‖g y‖ₑ := by
    intro y
    apply le_antisymm
    · exact iSup_le fun R => Set.indicator_le_self _ _ y
    · obtain ⟨n, hn⟩ := exists_nat_ge ‖y‖
      apply le_iSup_of_le n
      rw [Set.indicator_of_mem]
      simpa [B] using hn
  have hmeas : ∀ R : ℕ, AEMeasurable ((B R).indicator (fun y => ‖g y‖ₑ))
      (volume : Measure (Fin d → ℝ)) :=
    fun R => (hx1.aestronglyMeasurable.enorm).indicator (hB R)
  calc ∫⁻ y, ‖g y‖ₑ = ∫⁻ y, ⨆ R : ℕ, (B R).indicator (fun y => ‖g y‖ₑ) y := by
        simp_rw [hlim]
    _ = ⨆ R : ℕ, ∫⁻ y, (B R).indicator (fun y => ‖g y‖ₑ) y :=
        lintegral_iSup' hmeas (ae_of_all _ (fun y => fun ⦃R S : ℕ⦄ (hRS : R ≤ S) => hmono hRS y))
    _ = ⨆ R : ℕ, ∫⁻ y in B R, ‖g y‖ₑ := by
        simp_rw [lintegral_indicator (hB _)]
    _ ≤ ENNReal.ofReal ‖T‖ := iSup_le hR
