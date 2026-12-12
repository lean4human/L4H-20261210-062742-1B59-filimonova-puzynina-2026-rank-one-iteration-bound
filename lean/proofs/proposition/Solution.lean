-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S1.Words.RankOneMorphismIterationBound

open D5.S1.Words

private theorem upstream_image_eq (f : RankOneIteration.Morphism) (k : ℕ)
    (c : RankOneIteration.Letter) :
    RankOneMorphismIterationBound.image f k c = RankOneIteration.image f k c := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [RankOneMorphismIterationBound.image_succ, RankOneIteration.image, ih,
      RankOneMorphismIterationBound.subst, RankOneIteration.subst]

private theorem upstream_parikh_eq (w : RankOneIteration.Word) :
    RankOneMorphismIterationBound.parikh w = RankOneIteration.parikh w := rfl

private theorem upstream_factor_eq (x : ℕ → RankOneIteration.Letter) (i n : ℕ) :
    AbelianBorders.AbelianBorderQuestionDefs.factor x i n = RankOneIteration.factor x i n := rfl

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  refine ⟨fun words => 2 ^ (words.1.length + words.2.length), ?_, ?_⟩
  · have power : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
      Primrec₂.unpaired'.1 Nat.Primrec.pow
    have totalLength : Computable (fun words : RankOneIteration.Word × RankOneIteration.Word =>
        words.1.length + words.2.length) :=
      Computable₂.comp (Primrec₂.to_comp Primrec.nat_add)
        (Computable.comp Computable.list_length Computable.fst)
        (Computable.comp Computable.list_length Computable.snd)
    exact Computable₂.comp (Primrec₂.to_comp power) (Computable.const (2 : ℕ)) totalLength
  · intro f hne hp hprim hrank x hx
    have hprim' : RankOneMorphismIterationBound.Primitive f := by
      simpa only [RankOneMorphismIterationBound.Primitive, RankOneIteration.Primitive,
        upstream_image_eq] using hprim
    have hrank' : RankOneMorphismIterationBound.RankOne f := by
      simpa only [RankOneMorphismIterationBound.RankOne, RankOneIteration.RankOne,
        upstream_parikh_eq] using hrank
    have hx' : RankOneMorphismIterationBound.IsFixedWord f x := by
      simpa only [RankOneMorphismIterationBound.IsFixedWord, RankOneIteration.IsFixedWord,
        upstream_image_eq, upstream_factor_eq] using hx
    have h :=
      RankOneMorphismIterationBound.effective_iteration_bound f hne hp hprim' hrank' x hx'
    simpa only [RankOneMorphismIterationBound.UltimatelyAbelianPeriodic,
      RankOneIteration.UltimatelyAbelianPeriodic, RankOneMorphismIterationBound.OriginalCyclicBlockWitness,
      RankOneIteration.OriginalCyclicBlockWitness, RankOneMorphismIterationBound.Blocks,
      RankOneIteration.Blocks, RankOneMorphismIterationBound.AbelianEq, RankOneIteration.AbelianEq,
      upstream_image_eq, upstream_factor_eq, upstream_parikh_eq] using h
