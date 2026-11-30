import OMAStatements.S_mo_431487

namespace OMA.Mo431487

open Real

/-- A cosine wave of amplitude `A` and half-period `h`, vanishing at `-1`. -/
noncomputable def F (A h x : ℝ) : ℝ := A / 2 * (1 - Real.cos (π * (x + 1) / h))

lemma F_sub_le_lip {A h : ℝ} (hA : 0 ≤ A) (hh : 0 < h) (u v : ℝ) :
    |F A h u - F A h v| ≤ A / 2 * (π / h) * |u - v| := by
  unfold F
  have h1 : A / 2 * (1 - Real.cos (π * (u + 1) / h)) - A / 2 * (1 - Real.cos (π * (v + 1) / h))
      = A / 2 * (Real.cos (π * (v + 1) / h) - Real.cos (π * (u + 1) / h)) := by ring
  rw [h1, abs_mul, abs_of_nonneg (by positivity : 0 ≤ A / 2)]
  have h2 := Real.abs_cos_sub_cos_le (π * (v + 1) / h) (π * (u + 1) / h)
  have h3 : π * (v + 1) / h - π * (u + 1) / h = (π / h) * (v - u) := by field_simp; ring
  rw [h3, abs_mul, abs_of_pos (by positivity : 0 < π / h), abs_sub_comm v u] at h2
  calc A / 2 * |Real.cos (π * (v + 1) / h) - Real.cos (π * (u + 1) / h)|
      ≤ A / 2 * ((π / h) * |u - v|) := by gcongr
    _ = A / 2 * (π / h) * |u - v| := by ring

lemma F_nonneg {A h : ℝ} (hA : 0 ≤ A) (x : ℝ) : 0 ≤ F A h x := by
  unfold F
  have := Real.cos_le_one (π * (x + 1) / h)
  have : 0 ≤ 1 - Real.cos (π * (x + 1) / h) := by linarith
  positivity

lemma F_le {A h : ℝ} (hA : 0 ≤ A) (x : ℝ) : F A h x ≤ A := by
  unfold F
  have := Real.neg_one_le_cos (π * (x + 1) / h)
  nlinarith

lemma F_sub_le_A {A h : ℝ} (hA : 0 ≤ A) (u v : ℝ) : |F A h u - F A h v| ≤ A := by
  have h1 := F_nonneg (h := h) hA u
  have h2 := F_le (h := h) hA u
  have h3 := F_nonneg (h := h) hA v
  have h4 := F_le (h := h) hA v
  rw [abs_le]; constructor <;> linarith

lemma F_gap {A h : ℝ} (hA : 0 ≤ A) (hh : 0 < h) (m : ℕ) :
    A / 2 ≤ |F A h (-1 + m * h + h / 4) - F A h (-1 + m * h + 3 * h / 4)| := by
  unfold F
  have e1 : π * (-1 + m * h + h / 4 + 1) / h = π / 4 + m * π := by field_simp; ring
  have e2 : π * (-1 + m * h + 3 * h / 4 + 1) / h = (π - π / 4) + m * π := by field_simp; ring
  rw [e1, e2, Real.cos_add_nat_mul_pi, Real.cos_add_nat_mul_pi, Real.cos_pi_sub,
    Real.cos_pi_div_four]
  have hs : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.mpr (by norm_num)
  have key : A / 2 * (1 - (-1) ^ m * (√2 / 2)) - A / 2 * (1 - (-1) ^ m * -(√2 / 2))
      = -(A * (-1) ^ m * (√2 / 2)) := by ring
  rw [key, abs_neg, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
    abs_of_nonneg hA, abs_of_pos (by positivity : (0 : ℝ) < √2 / 2)]
  nlinarith

lemma F_modulus {α h : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hh : 0 < h) (u v : ℝ) :
    |F (h ^ α) h u - F (h ^ α) h v| ≤ 4 * |u - v| ^ α := by
  have hA : 0 ≤ h ^ α := Real.rpow_nonneg hh.le α
  have ht0 : 0 ≤ |u - v| := abs_nonneg _
  have htα : 0 ≤ |u - v| ^ α := Real.rpow_nonneg ht0 α
  rcases le_or_gt (|u - v|) h with hth | hth
  · rcases eq_or_lt_of_le ht0 with ht0' | htpos
    · have huv : u = v := by
        have := ht0'.symm
        rwa [abs_eq_zero, sub_eq_zero] at this
      subst huv
      simp [Real.zero_rpow hα0.ne']
    · have h1 := F_sub_le_lip hA hh u v
      have h2 : |u - v| / h ≤ (|u - v| / h) ^ α := by
        have := Real.rpow_le_rpow_of_exponent_ge (div_pos htpos hh) ((div_le_one hh).2 hth) hα1
        simpa using this
      have h3 : (|u - v| / h) ^ α = |u - v| ^ α / h ^ α := Real.div_rpow ht0 hh.le α
      have hhα : 0 < h ^ α := Real.rpow_pos_of_pos hh α
      have h4 : h ^ α * (|u - v| / h) ≤ |u - v| ^ α := by
        calc h ^ α * (|u - v| / h) ≤ h ^ α * (|u - v| ^ α / h ^ α) := by
              rw [← h3]; exact mul_le_mul_of_nonneg_left h2 hhα.le
          _ = |u - v| ^ α := by field_simp
      have h5 : h ^ α / 2 * (π / h) * |u - v| = (π / 2) * (h ^ α * (|u - v| / h)) := by ring
      have hpi := Real.pi_le_four
      have h6 : 0 ≤ h ^ α * (|u - v| / h) := by positivity
      nlinarith
  · have h1 := F_sub_le_A (h := h) hA u v
    have h2 : h ^ α ≤ |u - v| ^ α := Real.rpow_le_rpow hh.le hth.le hα0.le
    linarith


open OMA.S_mo_431487

/-- The point of the one-dimensional cube with coordinate `t`. -/
noncomputable def pt (t : ℝ) : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 t

lemma pt_apply (t : ℝ) (i : Fin 1) : pt t i = t := by
  fin_cases i; simp [pt]

lemma dist_fin_one (x y : EuclideanSpace ℝ (Fin 1)) : dist x y = |x 0 - y 0| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq dist_nonneg, Real.dist_eq]

lemma mem_cube_pt {t : ℝ} (h1 : -1 ≤ t) (h2 : t ≤ 1) : pt t ∈ cube 1 1 := by
  intro i; rw [pt_apply]; exact ⟨h1, h2⟩

lemma boxSum_eq {N : ℕ} (a b : Fin N → Fin 1 → ℝ) (k : Fin N → EuclideanSpace ℝ (Fin 1))
    {lo hi s t : ℝ} (hs : lo < s) (hst : s < t) (ht : t < hi)
    (hfree : ∀ j, ¬ (lo < a j 0 ∧ a j 0 < hi) ∧ ¬ (lo < b j 0 ∧ b j 0 < hi)) :
    boxSum a b k (pt s) = boxSum a b k (pt t) := by
  unfold boxSum
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hiff : (∀ i, pt s i ∈ Set.Icc (a j i) (b j i)) ↔
      (∀ i, pt t i ∈ Set.Icc (a j i) (b j i)) := by
    simp only [Fin.forall_fin_one, pt_apply, Set.mem_Icc]
    obtain ⟨ha, hb⟩ := hfree j
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by linarith, ?_⟩
      by_contra hcon
      push Not at hcon
      exact hb ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      refine ⟨?_, by linarith⟩
      by_contra hcon
      push Not at hcon
      exact ha ⟨by linarith, by linarith⟩
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hiff.1 h1) h2
  · exact absurd (hiff.2 h2) h1
  · rfl

end OMA.Mo431487

open OMA.Mo431487 OMA.S_mo_431487 in
theorem OMA.solution : type_of% @OMA.S_mo_431487.main := by
  intro H
  obtain ⟨r, hr, H⟩ := H 1 one_pos 1 1 one_pos one_pos
  set α : ℝ := min (r / 2) (1 / 2) with hα_def
  have hα0 : 0 < α := lt_min (by linarith) (by norm_num)
  have hαr : α < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hα1 : α ≤ 1 / 2 := min_le_right _ _
  obtain ⟨c, hc, N₀, H⟩ := H (fun t => 4 * t ^ α) (by simp [Real.zero_rpow hα0.ne'])
    (fun x hx y hy hxy => by
      have := Real.rpow_le_rpow hx hxy hα0.le
      simp only
      linarith)
    ((Real.continuousAt_rpow_const 0 α (Or.inr hα0.le)).const_mul 4).continuousWithinAt
  have hev : ∀ᶠ N : ℕ in Filter.atTop, 32 * c ≤ (N : ℝ) ^ (r - α) :=
    ((tendsto_rpow_atTop (sub_pos.2 hαr)).comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop _)
  obtain ⟨N, hN1, hN2⟩ := (hev.and (Filter.eventually_ge_atTop (max N₀ 1))).exists
  have hNpos : 0 < N := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hN2)
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN2
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (le_trans (le_max_right _ _) hN2)
  have hnpos : (0 : ℝ) < N := by linarith
  set h : ℝ := 1 / ((N : ℝ) + 1) with hh_def
  have hh : 0 < h := by positivity
  set A : ℝ := h ^ α with hA_def
  have hA : 0 ≤ A := Real.rpow_nonneg hh.le α
  let f : ↥(cube 1 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x => pt (F A h ((x : EuclideanSpace ℝ (Fin 1)) 0))
  have hdist : ∀ x y : ↥(cube 1 1), dist (f x) (f y) =
      |F A h ((x : EuclideanSpace ℝ (Fin 1)) 0) - F A h ((y : EuclideanSpace ℝ (Fin 1)) 0)| := by
    intro x y
    simp only [f]
    rw [dist_fin_one, pt_apply, pt_apply]
  have hdxy : ∀ x y : ↥(cube 1 1), dist x y =
      |(x : EuclideanSpace ℝ (Fin 1)) 0 - (y : EuclideanSpace ℝ (Fin 1)) 0| := by
    intro x y
    rw [Subtype.dist_eq, dist_fin_one]
  have huc : UniformContinuous f := by
    apply LipschitzWith.uniformContinuous (K := ⟨A / 2 * (Real.pi / h), by positivity⟩)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [hdist, hdxy]
    exact F_sub_le_lip hA hh _ _
  have hmod : ∀ x y, dist (f x) (f y) ≤ (fun t => 4 * t ^ α) (dist x y) := by
    intro x y
    rw [hdist, hdxy]
    exact F_modulus hα0 (by linarith) hh _ _
  obtain ⟨a, b, k, δ, hδ, happ⟩ := H N hN0 hNpos f huc hmod
  set T : Finset ℤ := (Finset.univ.image (fun j : Fin N => ⌊(a j 0 + 1) / h⌋)) ∪
    (Finset.univ.image (fun j : Fin N => ⌊(b j 0 + 1) / h⌋)) with hT
  have hTcard : T.card < ((Finset.range (2 * N + 2)).image (fun m : ℕ => (m : ℤ))).card := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    calc T.card ≤ _ + _ := Finset.card_union_le _ _
      _ ≤ N + N := add_le_add (Finset.card_image_le.trans (by simp))
          (Finset.card_image_le.trans (by simp))
      _ < 2 * N + 2 := by omega
  obtain ⟨z, hz, hzT⟩ := Finset.exists_mem_notMem_of_card_lt_card hTcard
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hz
  have hm' : m < 2 * N + 2 := Finset.mem_range.1 hm
  set lo : ℝ := -1 + m * h with hlo
  have hfree : ∀ j, ¬ (lo < a j 0 ∧ a j 0 < lo + h) ∧ ¬ (lo < b j 0 ∧ b j 0 < lo + h) := by
    intro j
    have key : ∀ e : ℝ, lo < e → e < lo + h → ⌊(e + 1) / h⌋ = (m : ℤ) := by
      intro e h1 h2
      rw [Int.floor_eq_iff]
      push_cast
      constructor
      · rw [le_div_iff₀ hh]; linarith
      · rw [div_lt_iff₀ hh]; linarith
    refine ⟨fun ⟨h1, h2⟩ => hzT ?_, fun ⟨h1, h2⟩ => hzT ?_⟩
    · rw [← key _ h1 h2]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    · rw [← key _ h1 h2]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have hNh : (2 * (N : ℝ) + 2) * h = 2 := by
    rw [hh_def]; field_simp
  have hmle : (m : ℝ) ≤ 2 * N + 1 := by
    have : m ≤ 2 * N + 1 := by omega
    exact_mod_cast this
  have hmh : (m : ℝ) * h ≤ (2 * N + 1) * h := mul_le_mul_of_nonneg_right hmle hh.le
  have hm0 : (0 : ℝ) ≤ m * h := by positivity
  have ht1 : -1 ≤ lo + h / 4 := by linarith
  have ht2 : lo + 3 * h / 4 ≤ 1 := by nlinarith
  let x1 : ↥(cube 1 1) := ⟨pt (lo + h / 4), mem_cube_pt ht1 (by linarith)⟩
  let x2 : ↥(cube 1 1) := ⟨pt (lo + 3 * h / 4), mem_cube_pt (by linarith) ht2⟩
  have hbox : boxSum a b k (pt (lo + h / 4)) = boxSum a b k (pt (lo + 3 * h / 4)) :=
    boxSum_eq a b k (lo := lo) (hi := lo + h) (by linarith) (by linarith) (by linarith) hfree
  have e1 := happ x1
  have e2 := happ x2
  have hfx : ‖f x1 - f x2‖ ≤ 2 * δ := by
    have hx : f x1 - f x2 = (boxSum a b k x2.val - f x2) - (boxSum a b k x1.val - f x1) := by
      have : boxSum a b k x1.val = boxSum a b k x2.val := hbox
      rw [this]; abel
    rw [hx]
    calc _ ≤ ‖boxSum a b k x2.val - f x2‖ + ‖boxSum a b k x1.val - f x1‖ := norm_sub_le _ _
      _ ≤ δ + δ := add_le_add e2 e1
      _ = 2 * δ := by ring
  have hgap : A / 2 ≤ ‖f x1 - f x2‖ := by
    rw [← dist_eq_norm, hdist]
    simp only [x1, x2, pt_apply]
    have := F_gap hA hh m
    simpa [hlo] using this
  have hδA : A / 4 ≤ δ := by linarith
  have hfinal : c * (N : ℝ) ^ (-r) ≤ A / 4 := by
    have s1 : (1 / (2 * (N : ℝ))) ^ α ≤ A := by
      rw [hA_def, hh_def]
      apply Real.rpow_le_rpow (by positivity) _ hα0.le
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have s2 : (1 / (2 * (N : ℝ))) ^ α = (1 / 2) ^ α * (1 / (N : ℝ)) ^ α := by
      rw [show (1 / (2 * (N : ℝ))) = (1 / 2) * (1 / (N : ℝ)) by field_simp]
      exact Real.mul_rpow (by norm_num) (by positivity)
    have s3 : (1 / 2 : ℝ) ≤ (1 / 2) ^ α := by
      have := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
        (show α ≤ 1 by linarith)
      simpa using this
    have s4 : (1 / (N : ℝ)) ^ α = (N : ℝ) ^ (-α) := by
      rw [Real.rpow_neg hnpos.le, one_div, Real.inv_rpow hnpos.le]
    have s5 : (N : ℝ) ^ (-r) = (N : ℝ) ^ (-α) * ((N : ℝ) ^ (r - α))⁻¹ := by
      rw [← Real.rpow_neg hnpos.le, ← Real.rpow_add hnpos]
      congr 1
      ring
    have s6 : 0 < (N : ℝ) ^ (r - α) := Real.rpow_pos_of_pos hnpos _
    have s7 : 0 < (N : ℝ) ^ (-α) := Real.rpow_pos_of_pos hnpos _
    have s8 : ((N : ℝ) ^ (r - α))⁻¹ ≤ (32 * c)⁻¹ := inv_anti₀ (by positivity) hN1
    have s9 : (1 / 2) * (N : ℝ) ^ (-α) ≤ A := by
      calc (1 / 2) * (N : ℝ) ^ (-α) ≤ (1 / 2) ^ α * (1 / (N : ℝ)) ^ α := by
            rw [s4]; exact mul_le_mul_of_nonneg_right s3 s7.le
        _ = (1 / (2 * (N : ℝ))) ^ α := s2.symm
        _ ≤ A := s1
    calc c * (N : ℝ) ^ (-r) = c * (N : ℝ) ^ (-α) * ((N : ℝ) ^ (r - α))⁻¹ := by rw [s5]; ring
      _ ≤ c * (N : ℝ) ^ (-α) * (32 * c)⁻¹ := by
          apply mul_le_mul_of_nonneg_left s8; positivity
      _ = (N : ℝ) ^ (-α) / 32 := by field_simp
      _ ≤ A / 4 := by linarith
  linarith
