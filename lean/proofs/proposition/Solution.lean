-- trureturing-ref: 6d94a047e581fac2102281f0aa115e7f82abe055
import Target
import D5.S3.Combinatorics.Graph.BalancedDoubleStars.SixLeafWitness

open SimpleGraph D5.S3.Combinatorics.Graph.BalancedDoubleStars

private def cyclicStarColor (x y : Fin 13) : Fin 3 :=
  let difference := (x.val + 13 - y.val) % 13
  if difference = 1 ∨ difference = 12 ∨ difference = 2 ∨ difference = 11 then 0
  else if difference = 3 ∨ difference = 10 ∨ difference = 4 ∨ difference = 9 then 1
  else 2

private theorem starForcesAtFourteen (color : Fin 14 → Fin 14 → Fin 3) :
    ∃ (x : Fin 14) (c : Fin 3),
      9 ≤ (Finset.univ.filter fun y => y ≠ x ∧ color x y ≠ c).card := by
  let neighbors : Finset (Fin 14) := Finset.univ.filter fun y => y ≠ 0
  let sameColor (c : Fin 3) : Finset (Fin 14) :=
    Finset.univ.filter fun y => y ≠ 0 ∧ color 0 y = c
  let otherColors (c : Fin 3) : Finset (Fin 14) :=
    Finset.univ.filter fun y => y ≠ 0 ∧ color 0 y ≠ c
  have neighborsCard : neighbors.card = 13 := by decide +kernel
  have partitionCard (c : Fin 3) : (sameColor c).card + (otherColors c).card = 13 := by
    have disjoint : Disjoint (sameColor c) (otherColors c) := by
      apply Finset.disjoint_left.mpr
      intro y hy hz
      exact (Finset.mem_filter.mp hz).2.2 (Finset.mem_filter.mp hy).2.2
    have covers : sameColor c ∪ otherColors c = neighbors := by
      ext y
      by_cases hy : y = 0 <;> by_cases hc : color 0 y = c <;>
        simp [sameColor, otherColors, neighbors, hy, hc]
    rw [← Finset.card_union_of_disjoint disjoint, covers, neighborsCard]
  have disjointColors {c d : Fin 3} (hcd : c ≠ d) : Disjoint (sameColor c) (sameColor d) := by
    apply Finset.disjoint_left.mpr
    intro y hy hz
    exact hcd ((Finset.mem_filter.mp hy).2.2.symm.trans (Finset.mem_filter.mp hz).2.2)
  have zeroOne : Disjoint (sameColor 0) (sameColor 1) := disjointColors (by decide)
  have zeroTwo : Disjoint (sameColor 0) (sameColor 2) := disjointColors (by decide)
  have oneTwo : Disjoint (sameColor 1) (sameColor 2) := disjointColors (by decide)
  have disjointTwo : Disjoint (sameColor 0 ∪ sameColor 1) (sameColor 2) := by
    apply Finset.disjoint_left.mpr
    intro y hy hz
    rcases Finset.mem_union.mp hy with hzero | hone
    · exact Finset.disjoint_left.mp zeroTwo hzero hz
    · exact Finset.disjoint_left.mp oneTwo hone hz
  have contained (c : Fin 3) : sameColor c ⊆ neighbors := by
    intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, (Finset.mem_filter.mp hy).2.1⟩
  have totalCard : (sameColor 0).card + (sameColor 1).card + (sameColor 2).card ≤ 13 := by
    rw [← Finset.card_union_of_disjoint zeroOne, ← Finset.card_union_of_disjoint disjointTwo,
      ← neighborsCard]
    exact Finset.card_le_card
      (Finset.union_subset (Finset.union_subset (contained 0) (contained 1)) (contained 2))
  by_contra noStar
  have largeDegree (c : Fin 3) : 5 ≤ (sameColor c).card := by
    have tooFew : (otherColors c).card < 9 :=
      Nat.lt_of_not_ge (fun enough => noStar ⟨0, c, enough⟩)
    have partition := partitionCard c
    omega
  have degreeZero := largeDegree 0
  have degreeOne := largeDegree 1
  have degreeTwo := largeDegree 2
  omega

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  refine ⟨4, 8, 14, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · refine ⟨⟨cyclicStarColor, ?_⟩, ?_⟩
    · decide +kernel
    · change ¬ (∃ (x : Fin 13) (c : Fin 3),
        9 ≤ (Finset.univ.filter fun y => y ≠ x ∧ cyclicStarColor x y ≠ c).card)
      decide +kernel
  · intro coloring
    exact starForcesAtFourteen coloring.val
  · obtain ⟨χ, twoSteps, _⟩ := exists_six_witness
    let color (x y : Fin 14) : Fin 3 := if h : x ≠ y then χ.get x y h else 0
    have symmetric (x y : Fin 14) : color x y = color y x := by
      by_cases h : x = y
      · subst y
        rfl
      · simp only [color, dif_pos h, dif_pos h.symm]
        exact EdgeLabeling.get_comm _ _ _
    have labelOfAdj {c : Fin 3} {x y : Fin 14}
        (adj : (χ.labelGraph c).Adj x y) : color x y = c := by
      obtain ⟨different, label⟩ := (TopEdgeLabeling.labelGraph_adj _ _).mp adj
      simpa only [color, dif_pos different] using label
    refine ⟨⟨color, symmetric⟩, ?_⟩
    rintro ⟨c, f, centerEdge, smallEdges, largeEdges⟩
    have pairProperty : ∀ (k : Fin 3) (x y : Fin 14),
        x = y ∨ (χ.labelGraph k).Adj x y ∨
          ∃ w, (χ.labelGraph k).Adj x w ∧ (χ.labelGraph k).Adj y w := by
      unfold allPairsTwoSteps at twoSteps
      exact of_decide_eq_true twoSteps
    have centersDistinct : f (.inl false) ≠ f (.inl true) :=
      fun equal => Bool.false_ne_true (Sum.inl.inj (f.injective equal))
    rcases (pairProperty c (f (.inl false)) (f (.inl true))).resolve_left centersDistinct with
      adjacent | ⟨w, smallAdjacent, largeAdjacent⟩
    · exact centerEdge (labelOfAdj adjacent)
    · have sameCard : Fintype.card (Bool ⊕ (Fin 4 ⊕ Fin 8)) = Fintype.card (Fin 14) := by
        decide +kernel
      have onto : Function.Surjective f :=
        ((Fintype.bijective_iff_injective_and_card
          (f : (Bool ⊕ (Fin 4 ⊕ Fin 8)) → Fin 14)).2 ⟨f.injective, sameCard⟩).2
      obtain ⟨z, rfl⟩ := onto w
      rcases z with (center | (smallLeaf | largeLeaf))
      · cases center
        · exact smallAdjacent.ne rfl
        · exact largeAdjacent.ne rfl
      · exact smallEdges smallLeaf (labelOfAdj smallAdjacent)
      · exact largeEdges largeLeaf (labelOfAdj largeAdjacent)
