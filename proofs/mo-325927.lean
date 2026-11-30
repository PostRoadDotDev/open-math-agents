import OMAStatements.S_mo_325927

namespace OMA.Mo325927

open AlgebraicGeometry TensorProduct MonoidAlgebra OMA.S_mo_325927

variable {d : ℕ}

/-- The standard basis vectors of `ℤ^d`, written multiplicatively. -/
def eb (i : Fin d) : Lat d := Multiplicative.ofAdd (Pi.single i 1)

lemma prod_eb (x : Lat d) : x = ∏ i, eb i ^ (Multiplicative.toAdd x i) := by
  apply Multiplicative.toAdd.injective
  funext j
  simp [eb, toAdd_prod, toAdd_zpow, Finset.sum_apply, Pi.single_apply]

lemma exists_s (M : Submonoid (Lat d)) (hM : Subgroup.closure (M : Set (Lat d)) = ⊤) :
    ∃ s ∈ M, ∀ x : Lat d, ∃ n : ℕ, x * s ^ n ∈ M := by
  have hdiff : ∀ x : Lat d, ∃ a ∈ M, ∃ b ∈ M, x = a * b⁻¹ := by
    intro x
    have hx : x ∈ Subgroup.closure (M : Set (Lat d)) := hM ▸ Subgroup.mem_top x
    induction hx using Subgroup.closure_induction with
    | mem x hx => exact ⟨x, hx, 1, M.one_mem, by simp⟩
    | one => exact ⟨1, M.one_mem, 1, M.one_mem, by simp⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      obtain ⟨c, hc, e, he, rfl⟩ := hy
      exact ⟨a * c, M.mul_mem ha hc, b * e, M.mul_mem hb he, by
        rw [mul_inv, mul_mul_mul_comm]⟩
    | inv x _ hx =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      exact ⟨b, hb, a, ha, by rw [mul_inv_rev, inv_inv]⟩
  choose a ha b hb hab using fun i => hdiff (eb (d := d) i)
  set s : Lat d := ∏ i, (a i * b i) with hs_def
  have hsM : s ∈ M := prod_mem fun i _ => M.mul_mem (ha i) (hb i)
  let T : Submonoid (Lat d) :=
    { carrier := {x | ∃ n : ℕ, x * s ^ n ∈ M}
      mul_mem' := by
        rintro x y ⟨n, hn⟩ ⟨m, hm⟩
        refine ⟨n + m, ?_⟩
        rw [pow_add, mul_mul_mul_comm]
        exact M.mul_mem hn hm
      one_mem' := ⟨0, by simp [M.one_mem]⟩ }
  have hMT : ∀ x ∈ M, x ∈ T := fun x hx => ⟨0, by simpa using hx⟩
  have hsplit : ∀ i, s = (a i * b i) * ∏ j ∈ Finset.univ.erase i, (a j * b j) := fun i =>
    (Finset.mul_prod_erase _ (fun j => a j * b j) (Finset.mem_univ i)).symm
  have hPM : ∀ i, ∏ j ∈ Finset.univ.erase i, (a j * b j) ∈ M := fun i =>
    prod_mem fun j _ => M.mul_mem (ha j) (hb j)
  have hainv : ∀ i, (a i)⁻¹ ∈ T := fun i => ⟨1, by
    rw [pow_one, hsplit i, mul_assoc, inv_mul_cancel_left]
    exact M.mul_mem (hb i) (hPM i)⟩
  have hbinv : ∀ i, (b i)⁻¹ ∈ T := fun i => ⟨1, by
    rw [pow_one, hsplit i, mul_comm (a i) (b i), mul_assoc, inv_mul_cancel_left]
    exact M.mul_mem (ha i) (hPM i)⟩
  have heb : ∀ i (c : ℤ), eb i ^ c ∈ T := by
    intro i c
    rcases Int.eq_nat_or_neg c with ⟨n, rfl | rfl⟩
    · rw [zpow_natCast, hab i]
      exact T.pow_mem (T.mul_mem (hMT _ (ha i)) (hbinv i)) n
    · rw [zpow_neg, zpow_natCast, ← inv_pow, hab i, mul_inv_rev, inv_inv]
      exact T.pow_mem (T.mul_mem (hMT _ (hb i)) (hainv i)) n
  refine ⟨s, hsM, fun x => ?_⟩
  have hx : x ∈ T := by
    rw [prod_eb x]
    exact prod_mem fun i _ => heb i _
  exact hx

end OMA.Mo325927

open OMA.Mo325927 OMA.S_mo_325927 AlgebraicGeometry TensorProduct MonoidAlgebra in
theorem OMA.solution : type_of% @OMA.S_mo_325927.main := by
  intro d M hM
  obtain ⟨s, hsM, hs⟩ := exists_s M hM
  have hinj : Function.Injective (incl M) := by
    intro x y hxy
    exact MonoidAlgebra.mapDomain_injective (R := ℂ) (f := ((↑) : M → Lat d))
      Subtype.val_injective hxy
  refine ⟨?_, ?_, ?_⟩
  · let _ : Algebra (MonoidAlgebra ℂ M) (MonoidAlgebra ℂ (Lat d)) :=
      (incl M).toRingHom.toAlgebra
    have halg : ∀ z, algebraMap (MonoidAlgebra ℂ M) (MonoidAlgebra ℂ (Lat d)) z = incl M z :=
      fun _ => rfl
    have hS : algebraMap (MonoidAlgebra ℂ M) (MonoidAlgebra ℂ (Lat d)) (of ℂ M ⟨s, hsM⟩) =
        of ℂ (Lat d) s := by
      rw [halg]; simp [incl]
    have : IsLocalization.Away (of ℂ M ⟨s, hsM⟩) (MonoidAlgebra ℂ (Lat d)) := by
      refine IsLocalization.Away.mk _ ?_ ?_ ?_
      · rw [hS]; exact (Group.isUnit s).map (of ℂ (Lat d))
      · intro f
        rw [hS]
        induction f using MonoidAlgebra.induction_linear with
        | zero => exact ⟨0, 0, by simp⟩
        | add f g hf hg =>
          obtain ⟨n₁, a₁, h₁⟩ := hf
          obtain ⟨n₂, a₂, h₂⟩ := hg
          refine ⟨n₁ + n₂,
            a₁ * (of ℂ M ⟨s, hsM⟩) ^ n₂ + a₂ * (of ℂ M ⟨s, hsM⟩) ^ n₁, ?_⟩
          rw [map_add, map_mul, map_mul, map_pow, map_pow, hS, ← h₁, ← h₂]
          ring
        | single x c =>
          obtain ⟨n, hn⟩ := hs x
          refine ⟨n, single ⟨x * s ^ n, hn⟩ c, ?_⟩
          rw [halg]
          simp [incl, MonoidAlgebra.of_apply, single_mul_single]
      · intro a b h
        exact ⟨0, by simpa using hinj h⟩
    exact IsOpenImmersion.of_isLocalization (of ℂ M ⟨s, hsM⟩)
  · rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical]
    intro x hx
    have hx0 : x = 0 := hinj (by simpa using hx)
    rw [hx0]
    exact zero_mem _
  · let φ : M →* MonoidAlgebra ℂ (Lat d) ⊗[ℂ] MonoidAlgebra ℂ M :=
      { toFun := fun m => of ℂ (Lat d) (m : Lat d) ⊗ₜ of ℂ M m
        map_one' := by
          show of ℂ (Lat d) ((1 : M) : Lat d) ⊗ₜ[ℂ] of ℂ M (1 : M) = 1
          rw [OneMemClass.coe_one, map_one, map_one, Algebra.TensorProduct.one_def]
        map_mul' := fun m n => by simp [Algebra.TensorProduct.tmul_mul_tmul] }
    refine ⟨MonoidAlgebra.lift ℂ _ M φ, ?_, ?_, ?_⟩
    · refine MonoidAlgebra.algHom_ext (fun m => ?_) (Subsingleton.elim _ _)
      simp [φ, MonoidAlgebra.lift_single]
    · refine MonoidAlgebra.algHom_ext (fun m => ?_) (Subsingleton.elim _ _)
      simp [φ, MonoidAlgebra.lift_single]
    · refine MonoidAlgebra.algHom_ext (fun m => ?_) (Subsingleton.elim _ _)
      simp [φ, MonoidAlgebra.lift_single, incl]
