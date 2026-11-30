import OMAStatements.S_mo_45772

namespace OMA.Mo45772

/-- A hom out of a simple group that does not embed in the target is trivial. -/
lemma hom_eq_one {A B : Type*} [Group A] [Group B] [IsSimpleGroup A]
    (h : ¬ ∃ K : Subgroup B, Nonempty (A ≃* K)) (f : A →* B) : f = 1 := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal f.ker f.normal_ker with hk | hk
  · exact absurd ⟨f.range, ⟨MonoidHom.ofInjective ((MonoidHom.ker_eq_bot_iff f).mp hk)⟩⟩ h
  · ext x
    have hx : x ∈ f.ker := hk ▸ Subgroup.mem_top x
    simpa using hx

lemma card_hom_eq_one {A B : Type*} [Group A] [Group B] [IsSimpleGroup A]
    (h : ¬ ∃ K : Subgroup B, Nonempty (A ≃* K)) : Nat.card (A →* B) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun f g => (hom_eq_one h f).trans (hom_eq_one h g).symm⟩, ⟨1⟩⟩

end OMA.Mo45772

open OMA.Mo45772 in
theorem OMA.solution : type_of% @OMA.S_mo_45772.main := by
  intro G H _ _ _ _ _ _ hGH hHG
  rw [card_hom_eq_one hGH, card_hom_eq_one hHG]
