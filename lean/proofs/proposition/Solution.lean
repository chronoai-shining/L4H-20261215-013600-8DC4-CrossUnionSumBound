import Target

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro n _ F G nonemptyF nonemptyG cross
  have complementaryUnion (B : Finset (Fin n)) : Bᶜ ∪ B = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    by_cases hx : x ∈ B
    · exact Finset.mem_union_right _ hx
    · exact Finset.mem_union_left _ (Finset.mem_compl.mpr hx)
  have fullUnion (B : Finset (Fin n)) : Finset.univ ∪ B = Finset.univ :=
    Finset.eq_univ_of_forall fun x => Finset.mem_union_left _ (Finset.mem_univ x)
  let complements := G.image (fun B => Bᶜ)
  have separate : Disjoint F complements := by
    rw [Finset.disjoint_left]
    intro A hA hComp
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hComp
    exact cross Bᶜ hA B hB (complementaryUnion B)
  have complementCard : complements.card = G.card :=
    Finset.card_image_of_injective _ compl_injective
  have totalCard : (F ∪ complements).card = F.card + G.card := by
    rw [Finset.card_union_of_disjoint separate, complementCard]
  let allSets := (Finset.univ : Finset (Fin n)).powerset
  have allCard : allSets.card = 2 ^ n := by simp [allSets]
  have totalSubset : F ∪ complements ⊆ allSets := by
    intro A _
    exact Finset.mem_powerset.mpr (Finset.subset_univ A)
  refine ⟨by simpa only [totalCard, allCard] using Finset.card_le_card totalSubset, ?_⟩
  intro cardEq
  have full : F ∪ complements = allSets :=
    Finset.eq_of_subset_of_card_le totalSubset (by rw [totalCard, allCard, cardEq])
  by_contra noWitness
  have addPoint (A : Finset (Fin n)) (hA : A ∈ F) (x : Fin n) : insert x A ∈ F := by
    have present : insert x A ∈ F ∪ complements := by
      rw [full]
      exact Finset.mem_powerset.mpr (Finset.subset_univ _)
    rcases Finset.mem_union.mp present with h | h
    · exact h
    · obtain ⟨B, hB, complement⟩ := Finset.mem_image.mp h
      have completes : insert x (A ∪ B) = Finset.univ := by
        rw [← Finset.insert_union, ← complement, complementaryUnion]
      have missing : x ∉ A ∪ B := by
        intro hmem
        exact cross A hA B hB (by simpa [Finset.insert_eq_of_mem hmem] using completes)
      have almost : (A ∪ B).card + 1 = n := by
        simpa [Finset.card_insert_of_notMem missing] using congrArg Finset.card completes
      exact (noWitness ⟨A, hA, B, hB, almost⟩).elim
  obtain ⟨A, hA⟩ := nonemptyF
  have extend (E : Finset (Fin n)) : E ∪ A ∈ F := by
    induction E using Finset.induction_on with
    | empty => simpa using hA
    | insert x E _ ih => simpa [Finset.insert_union] using addPoint (E ∪ A) ih x
  have univMem : (Finset.univ : Finset (Fin n)) ∈ F := by
    simpa [fullUnion] using extend Finset.univ
  obtain ⟨B, hB⟩ := nonemptyG
  exact cross Finset.univ univMem B hB (fullUnion B)
