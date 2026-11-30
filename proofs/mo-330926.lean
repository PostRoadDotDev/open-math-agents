import OMAStatements.S_mo_330926

theorem OMA.solution : type_of% @OMA.S_mo_330926.main := by
  intro R _ _ x
  constructor
  · rintro ⟨r, rfl⟩ d hd P _ hP
    refine ⟨LocalizedModule.mkLinearMap P.primeCompl R r, ?_⟩
    have := LinearMap.congr_fun (IsLocalizedModule.map_comp P.primeCompl
      (LocalizedModule.mkLinearMap P.primeCompl R)
      (LocalizedModule.mkLinearMap P.primeCompl (FractionRing R))
      (Algebra.linearMap R (FractionRing R))) r
    simpa using this
  · intro h
    obtain ⟨⟨b, ⟨a, ha⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) x
    by_contra hx
    have hb : (Ideal.Quotient.mk (Ideal.span {a}) b) ≠ 0 := by
      intro h0
      apply hx
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
      obtain ⟨c, rfl⟩ := h0
      refine ⟨c, ?_⟩
      rw [IsLocalization.eq_mk'_iff_mul_eq]
      simp [mul_comm]
    obtain ⟨P, hP, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R
      (Ideal.Quotient.mk (Ideal.span {a}) b) hb
    have hPp : P.IsPrime := hP.isPrime
    obtain ⟨y, hy⟩ := h a ha P hP
    induction y using LocalizedModule.induction_on with
    | h r s =>
      rw [IsLocalizedModule.mk_eq_mk', IsLocalizedModule.map_mk',
        LocalizedModule.mkLinearMap_apply, IsLocalizedModule.mk_eq_mk',
        IsLocalizedModule.mk'_eq_mk'_iff] at hy
      obtain ⟨u, hu⟩ := hy
      have hspec := IsLocalization.mk'_spec (FractionRing R) b ⟨a, ha⟩
      simp only [Submonoid.smul_def, one_smul, Algebra.smul_def, Algebra.linearMap_apply] at hu hspec
      have key : (u : R) * s * b = u * r * a := by
        apply IsFractionRing.injective R (FractionRing R)
        simp only [map_mul]
        linear_combination (algebraMap R (FractionRing R) a) * hu -
          (algebraMap R (FractionRing R) u * algebraMap R (FractionRing R) s) * hspec
      have hmem : (u : R) * s ∈ (⊥ : Submodule R (R ⧸ Ideal.span {a})).colon
          {Ideal.Quotient.mk (Ideal.span {a}) b} := by
        rw [Submodule.mem_colon_singleton, Submodule.mem_bot, Algebra.smul_def,
          Ideal.Quotient.algebraMap_eq, ← map_mul, key, map_mul,
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self a), mul_zero]
      rcases hPp.mem_or_mem (hle hmem) with h1 | h1
      · exact u.2 h1
      · exact s.2 h1
