-- trureturing-ref: 7f32ba0767dc9a7b0338f97e5bca12f70aeb7aca
import Target
import D5.S3.Combinatorics.Graph.DoubleStars.StarDominantThreeColor

open SimpleGraph
open D5.S3.Combinatorics.Graph.BalancedDoubleStars
open D5.S3.Combinatorics.Graph.DoubleStars

private abbrev Coloring (n : ℕ) :=
  {color : Fin n → Fin n → Fin 3 // ∀ x y, color x y = color y x}

private def starNeighbors {n : ℕ} (coloring : Coloring n) (x : Fin n) (c : Fin 3) :
    Finset (Fin n) :=
  Finset.univ.filter fun y => y ≠ x ∧ coloring.val x y ≠ c

private theorem mem_starNeighbors {n : ℕ} {coloring : Coloring n} {x y : Fin n}
    {c : Fin 3} :
    y ∈ starNeighbors coloring x c ↔ y ≠ x ∧ coloring.val x y ≠ c := by
  simp [starNeighbors]

private def HasStar (b : ℕ) {n : ℕ} (coloring : Coloring n) : Prop :=
  ∃ (x : Fin n) (c : Fin 3), b + 1 ≤ (starNeighbors coloring x c).card

private def HasDoubleStar (a b : ℕ) {n : ℕ} (coloring : Coloring n) : Prop :=
  ∃ (c : Fin 3) (f : (Bool ⊕ (Fin a ⊕ Fin b)) ↪ Fin n),
    coloring.val (f (.inl false)) (f (.inl true)) ≠ c ∧
    (∀ i : Fin a, coloring.val (f (.inl false)) (f (.inr (.inl i))) ≠ c) ∧
    (∀ j : Fin b, coloring.val (f (.inl true)) (f (.inr (.inr j))) ≠ c)

private def Matches {n : ℕ} (χ : TopEdgeLabeling (Fin n) (Fin 3))
    (coloring : Coloring n) : Prop :=
  ∀ (x y : Fin n) (c : Fin 3), x ≠ y →
    ((χ.labelGraph c).Adj x y ↔ coloring.val x y = c)

private def toLabeling {n : ℕ} (coloring : Coloring n) : TopEdgeLabeling (Fin n) (Fin 3) :=
  EdgeLabeling.mk (fun x y _ => coloring.val x y) (fun x y _ => coloring.property y x)

private theorem toLabeling_matches {n : ℕ} (coloring : Coloring n) :
    Matches (toLabeling coloring) coloring := by
  intro x y c hxy
  rw [TopEdgeLabeling.labelGraph_adj]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hxy, h⟩⟩

private theorem edge_has_color {n : ℕ} (χ : TopEdgeLabeling (Fin n) (Fin 3))
    {x y : Fin n} (hxy : x ≠ y) : ∃ c, (χ.labelGraph c).Adj x y := by
  simp only [TopEdgeLabeling.labelGraph_adj]
  exact ⟨_, ⟨hxy, rfl⟩⟩

-- Totalize the edge coloring with zero on the diagonal.
private noncomputable def labelColor {n : ℕ} (χ : TopEdgeLabeling (Fin n) (Fin 3))
    (x y : Fin n) : Fin 3 :=
  if hxy : x ≠ y then Classical.choose (edge_has_color χ hxy) else 0

private theorem labelColor_eq {n : ℕ} (χ : TopEdgeLabeling (Fin n) (Fin 3))
    {x y : Fin n} (c : Fin 3) (hxy : x ≠ y) :
    (χ.labelGraph c).Adj x y ↔ labelColor χ x y = c := by
  rw [labelColor, dite_eq_left hxy]
  have hchosen := Classical.choose_spec (edge_has_color χ hxy)
  constructor
  · intro hc
    rw [TopEdgeLabeling.labelGraph_adj] at hchosen hc
    obtain ⟨_, hchosen⟩ := hchosen
    obtain ⟨_, hc⟩ := hc
    exact hchosen.symm.trans hc
  · intro hc
    rw [← hc]
    exact hchosen

private noncomputable def fromLabeling {n : ℕ} (χ : TopEdgeLabeling (Fin n) (Fin 3)) :
    Coloring n := by
  refine ⟨labelColor χ, ?_⟩
  intro x y
  by_cases hxy : x = y
  · subst y
    rfl
  · have h : (χ.labelGraph (labelColor χ y x)).Adj y x :=
      (labelColor_eq χ _ (Ne.symm hxy)).2 rfl
    exact (labelColor_eq χ _ hxy).1
      (@Std.Symm.symm _ _ (χ.labelGraph (labelColor χ y x)).symm y x h)

private theorem fromLabeling_matches {n : ℕ} (χ : TopEdgeLabeling (Fin n) (Fin 3)) :
    Matches χ (fromLabeling χ) :=
  fun _ _ c hxy => labelColor_eq χ c hxy

private theorem omission_adj {n : ℕ} {χ : TopEdgeLabeling (Fin n) (Fin 3)}
    {coloring : Coloring n} (agreement : Matches χ coloring)
    (x y : Fin n) (c : Fin 3) :
    ((χ.labelGraph c)ᶜ).Adj x y ↔ x ≠ y ∧ coloring.val x y ≠ c := by
  rw [SimpleGraph.compl_adj]
  constructor
  · rintro ⟨hne, hnc⟩
    exact ⟨hne, fun hc => hnc ((agreement x y c hne).2 hc)⟩
  · rintro ⟨hne, hnc⟩
    exact ⟨hne, fun hc => hnc ((agreement x y c hne).1 hc)⟩

private theorem star_copy_iff (b : ℕ) {n : ℕ} {χ : TopEdgeLabeling (Fin n) (Fin 3)}
    {coloring : Coloring n} (agreement : Matches χ coloring) :
    AffinePalette.HasCopy (starGraph (.inl () : Unit ⊕ Fin (b + 1))) χ ↔
      HasStar b coloring := by
  constructor
  · rintro ⟨c, f, hf⟩
    let x := f (.inl ())
    refine ⟨x, c, ?_⟩
    let leaf (i : Fin (b + 1)) : starNeighbors coloring x c := by
      have hedge : (starGraph (.inl () : Unit ⊕ Fin (b + 1))).Adj (.inl ()) (.inr i) := by
        simp [SimpleGraph.starGraph]
      have hadj : ((χ.labelGraph c)ᶜ).Adj x (f (.inr i)) :=
        (map_le_iff_le_comap.mp hf) hedge
      obtain ⟨hne, hnc⟩ := (omission_adj agreement x (f (.inr i)) c).1 hadj
      exact ⟨f (.inr i), mem_starNeighbors.mpr ⟨Ne.symm hne, hnc⟩⟩
    have hinj : Function.Injective leaf := by
      intro i j hij
      exact Sum.inr.inj (f.injective (congrArg Subtype.val hij))
    simpa only [Fintype.card_fin, Fintype.card_coe] using
      Fintype.card_le_of_injective leaf hinj
  · rintro ⟨x, c, hcard⟩
    let neighbors := starNeighbors coloring x c
    have hsize : b + 1 ≤ Fintype.card ↥neighbors := by
      simpa only [Fintype.card_coe] using hcard
    let leaf : Fin (b + 1) ↪ ↥neighbors :=
      (Fin.castLEEmb hsize).trans (Fintype.equivFin ↥neighbors).symm.toEmbedding
    have leaf_spec (i : Fin (b + 1)) :
        (leaf i).val ≠ x ∧ coloring.val x (leaf i).val ≠ c :=
      mem_starNeighbors.mp (leaf i).property
    let f : (Unit ⊕ Fin (b + 1)) ↪ Fin n :=
      ⟨Sum.elim (fun _ => x) (fun i => (leaf i).val), by
        intro u v huv
        rcases u with (u | i) <;> rcases v with (v | j)
        · cases u
          cases v
          rfl
        · exact ((leaf_spec j).1 huv.symm).elim
        · exact ((leaf_spec i).1 huv).elim
        · exact congrArg Sum.inr (leaf.injective (Subtype.ext huv))⟩
    have leaf_adj (i : Fin (b + 1)) :
        ((χ.labelGraph c)ᶜ).Adj (f (.inl ())) (f (.inr i)) :=
      (omission_adj agreement x (leaf i).val c).2
        ⟨Ne.symm (leaf_spec i).1, (leaf_spec i).2⟩
    refine ⟨c, f, map_le_iff_le_comap.mpr ?_⟩
    intro u v huv
    change ((χ.labelGraph c)ᶜ).Adj (f u) (f v)
    rcases u with (u | i) <;> rcases v with (v | j)
    · cases u
      cases v
      simp [SimpleGraph.starGraph] at huv
    · cases u
      exact leaf_adj j
    · cases v
      exact @Std.Symm.symm _ _ ((χ.labelGraph c)ᶜ).symm _ _ (leaf_adj i)
    · simp [SimpleGraph.starGraph] at huv

private theorem forces_star_iff (b n : ℕ) :
    AffinePalette.Forces 3 (starGraph (.inl () : Unit ⊕ Fin (b + 1))) n ↔
      ∀ coloring : Coloring n, HasStar b coloring := by
  constructor
  · intro forces coloring
    exact (star_copy_iff b (toLabeling_matches coloring)).1 (forces (toLabeling coloring))
  · intro everyColoring χ
    exact (star_copy_iff b (fromLabeling_matches χ)).2 (everyColoring (fromLabeling χ))

private theorem doubleStar_copy_iff (a b : ℕ) {n : ℕ}
    {χ : TopEdgeLabeling (Fin n) (Fin 3)} {coloring : Coloring n}
    (agreement : Matches χ coloring) :
    AffinePalette.HasCopy (AffinePalette.doubleStar a b) χ ↔
      HasDoubleStar a b coloring := by
  constructor
  · rintro ⟨c, f, hf⟩
    have hOmits {u v : AffinePalette.DoubleStarVertices a b}
        (h : (AffinePalette.doubleStar a b).Adj u v) : coloring.val (f u) (f v) ≠ c :=
      ((omission_adj agreement (f u) (f v) c).1 ((map_le_iff_le_comap.mp hf) h)).2
    refine ⟨c, f, hOmits ?_, fun i => hOmits ?_, fun j => hOmits ?_⟩
    · exact Bool.false_ne_true
    · rfl
    · rfl
  · rintro ⟨c, f, hcenter, hleft, hright⟩
    have centerAdj : ((χ.labelGraph c)ᶜ).Adj (f (.inl false)) (f (.inl true)) :=
      (omission_adj agreement _ _ c).2
        ⟨f.injective.ne (fun e => Bool.false_ne_true (Sum.inl.inj e)), hcenter⟩
    have leftAdj (i : Fin a) :
        ((χ.labelGraph c)ᶜ).Adj (f (.inl false)) (f (.inr (.inl i))) :=
      (omission_adj agreement _ _ c).2 ⟨f.injective.ne (by intro h; cases h), hleft i⟩
    have rightAdj (j : Fin b) :
        ((χ.labelGraph c)ᶜ).Adj (f (.inl true)) (f (.inr (.inr j))) :=
      (omission_adj agreement _ _ c).2 ⟨f.injective.ne (by intro h; cases h), hright j⟩
    refine ⟨c, f, map_le_iff_le_comap.mpr ?_⟩
    intro u v huv
    change ((χ.labelGraph c)ᶜ).Adj (f u) (f v)
    rcases u with (head | (i | j)) <;> rcases v with (head' | (i' | j'))
    all_goals try cases head
    all_goals try cases head'
    all_goals
      first
      | exact centerAdj
      | exact @Std.Symm.symm _ _ ((χ.labelGraph c)ᶜ).symm _ _ centerAdj
      | exact leftAdj _
      | exact @Std.Symm.symm _ _ ((χ.labelGraph c)ᶜ).symm _ _ (leftAdj _)
      | exact rightAdj _
      | exact @Std.Symm.symm _ _ ((χ.labelGraph c)ᶜ).symm _ _ (rightAdj _)
      | simp [AffinePalette.doubleStar] at huv

private theorem solve (a : ℕ) (ha : 4 ≤ a) : wishpool_target_prop := by
  let b := 2 * a + 2
  let n := 3 * a + 5
  have hFamily := star_dominant_counterexamples a ha
  change IsLeast {m | AffinePalette.Forces 3 (starGraph (.inl () : Unit ⊕ Fin (b + 1))) m} n ∧
    a + b + 2 < n ∧
    (∃ χ : TopEdgeLabeling (Fin n) (Fin 3), ¬ AffinePalette.HasCopy (AffinePalette.doubleStar a b) χ)
    at hFamily
  obtain ⟨hLeast, hStrict, χ, hAvoid⟩ := hFamily
  -- Membership at any smaller order contradicts the minimality of n.
  have hSmall : ∃ coloring : Coloring (a + b + 1), ¬ HasStar b coloring := by
    rw [← not_forall]
    intro everyColoring
    have hForces := (forces_star_iff b (a + b + 1)).2 everyColoring
    have hn_le : n ≤ a + b + 1 := hLeast.2 hForces
    omega
  have hLarge : ∀ coloring : Coloring n, HasStar b coloring :=
    (forces_star_iff b n).1 hLeast.1
  have hDouble : ¬ HasDoubleStar a b (fromLabeling χ) :=
    fun h => hAvoid ((doubleStar_copy_iff a b (fromLabeling_matches χ)).2 h)
  unfold wishpool_target_prop
  exact ⟨a, b, n, by omega, by dsimp [b]; omega, le_of_lt hStrict,
    hSmall, hLarge, ⟨fromLabeling χ, hDouble⟩⟩

theorem wishpool_solution : wishpool_target_prop :=
  solve 4 (by decide)
