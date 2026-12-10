-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S1.Words.RankOneMorphismIterationBound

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
    exact D5.S1.Words.RankOneMorphismIterationBound.effective_iteration_bound f hne hp hprim hrank x hx
