import OMAReductions.R_Erdos32_erdos_32_R3

theorem OMA.solution : OMA.R_Erdos32_erdos_32_R3.H1 := by
  classical
  intro A hA N
  have hsplit : (Finset.Icc 1 N).filter (· ∈ A ∪ Nat.succ '' A) ⊆
      (Finset.Icc 1 N).filter (· ∈ A) ∪ ((Finset.Icc 1 N).filter (· ∈ A)).image Nat.succ := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_union, Set.mem_image] at hn
    obtain ⟨⟨h1, h2⟩, h3 | ⟨a, ha, rfl⟩⟩ := hn
    · exact Finset.mem_union_left _ (by simp [h1, h2, h3])
    · apply Finset.mem_union_right
      have := hA a ha
      exact Finset.mem_image.2 ⟨a, by simp only [Finset.mem_filter, Finset.mem_Icc]; exact ⟨by omega, ha⟩, rfl⟩
  calc _ ≤ _ := Finset.card_le_card hsplit
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := by
      rw [two_mul]
      exact Nat.add_le_add_left Finset.card_image_le _
