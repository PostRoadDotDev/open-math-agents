import OMAStatements.S_mo_252263

namespace OMA.Mo252263

open scoped TensorProduct
open Module Matrix

/-- A field of degree `n` that splits a central simple algebra of degree `n` embeds in it. -/
theorem embed {k : Type*} {A : Type*} {K : Type*} [Field k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] [IsSimpleRing A] [Field K] [Algebra k K] [FiniteDimensional k K]
    (n : ℕ) (hA : finrank k A = n ^ 2) (hK : finrank k K = n)
    (e : (K ⊗[k] A) ≃ₐ[K] Matrix (Fin n) (Fin n) K) : Nonempty (K →ₐ[k] A) := by
  classical
  let φ : A →ₐ[k] Matrix (Fin n) (Fin n) K :=
    (e.toAlgHom.restrictScalars k).comp Algebra.TensorProduct.includeRight
  let modA : Module A (Fin n → K) :=
    { smul := fun a v => (φ a) *ᵥ v
      one_smul := fun v => by
        show (φ 1) *ᵥ v = v
        rw [map_one, Matrix.one_mulVec]
      mul_smul := fun a b v => by
        show (φ (a * b)) *ᵥ v = (φ a) *ᵥ ((φ b) *ᵥ v)
        rw [map_mul, Matrix.mulVec_mulVec]
      smul_zero := fun a => Matrix.mulVec_zero _
      smul_add := fun a v w => Matrix.mulVec_add _ _ _
      add_smul := fun a b v => by
        show (φ (a + b)) *ᵥ v = (φ a) *ᵥ v + (φ b) *ᵥ v
        rw [map_add, Matrix.add_mulVec]
      zero_smul := fun v => by
        show (φ 0) *ᵥ v = 0
        rw [map_zero, Matrix.zero_mulVec] }
  have smul_def : ∀ (a : A) (v : Fin n → K), a • v = (φ a) *ᵥ v := fun _ _ => rfl
  have tower : IsScalarTower k A (Fin n → K) := ⟨fun c a v => by
    rw [smul_def, smul_def, map_smul, Matrix.smul_mulVec]⟩
  have comm : ∀ (a : A) (c : K) (v : Fin n → K), a • (c • v) = c • (a • v) :=
    fun a c v => Matrix.mulVec_smul _ _ _
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  have : Module.Finite A (Fin n → K) := Module.Finite.of_restrictScalars_finite k A (Fin n → K)
  have hiso : IsIsotypic A (A × (Fin n → K)) := IsSimpleRing.isIsotypic A _
  obtain ⟨N, -, S, hS, -⟩ := hiso.linearEquiv_fun
  have := hS
  have : Nontrivial S := IsSimpleModule.nontrivial A S
  have hT : IsIsotypicOfType A (A × (Fin n → K)) S := hiso S
  have hTA := hT.of_injective (LinearMap.inl A A (Fin n → K)) LinearMap.inl_injective
  have hTV := hT.of_injective (LinearMap.inr A A (Fin n → K)) LinearMap.inr_injective
  obtain ⟨m, ⟨eA⟩⟩ := hTA.linearEquiv_fun
  obtain ⟨r, ⟨eV⟩⟩ := hTV.linearEquiv_fun
  have : Module.Finite k S :=
    Module.Finite.of_injective ((S.subtype).restrictScalars k) Subtype.val_injective
  have hd : 0 < finrank k S := Module.finrank_pos
  have h1 : finrank k A = m * finrank k S := by
    rw [(eA.restrictScalars k).finrank_eq, Module.finrank_pi_fintype]
    simp
  have h2 : finrank k (Fin n → K) = r * finrank k S := by
    rw [(eV.restrictScalars k).finrank_eq, Module.finrank_pi_fintype]
    simp
  have h3 : finrank k (Fin n → K) = n ^ 2 := by
    rw [Module.finrank_pi_fintype]
    simp [hK, sq]
  have hmr : m = r := Nat.eq_of_mul_eq_mul_right hd (by rw [← h1, ← h2, hA, h3])
  subst hmr
  let f : (Fin n → K) ≃ₗ[A] A := eV.trans eA.symm
  have key : ∀ (c : K) (x : A), f (c • f.symm x) = x * f (c • f.symm 1) := by
    intro c x
    have hx : f.symm x = x • f.symm 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    rw [hx, ← comm, map_smul, smul_eq_mul]
  refine ⟨{ toFun := fun c => f (c • f.symm 1)
            map_one' := by simp
            map_mul' := fun c d => by
              have h := key d (f (c • f.symm 1))
              rw [LinearEquiv.symm_apply_apply] at h
              rw [← h, ← mul_smul, mul_comm d c]
            map_zero' := by simp
            map_add' := fun c d => by simp [add_smul]
            commutes' := fun r => by
              rw [algebraMap_smul, ← algebraMap_smul A r (f.symm 1), map_smul,
                LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one] }⟩

end OMA.Mo252263

open OMA.Mo252263 in
theorem OMA.solution : type_of% @OMA.S_mo_252263.main := by
  intro k A K _ _ _ _ _ _ _ _ _ _ _ n hA hK hsplit
  obtain ⟨e⟩ := hsplit
  exact ⟨K, inferInstance, inferInstance, inferInstance, hK, inferInstance, inferInstance,
    embed n hA hK e, ⟨e⟩⟩
