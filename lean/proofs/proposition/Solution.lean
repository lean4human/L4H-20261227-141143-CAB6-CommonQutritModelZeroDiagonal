import Target

theorem wishpool_solution : wishpool_target_prop := by
  intro s l hs hl h
  have z (a : Fin 5) (i j : Fin 3) : s a i * l i j * s a j = 0 := by
    have pos (x y : Fin 3) := mul_nonneg (mul_nonneg (hs.1 a x) (hl.1 x y)) (hs.1 a y)
    have t := h a
    unfold routSameMapProbability at t
    have row := (Finset.sum_eq_zero_iff_of_nonneg
      (fun x _ => Finset.sum_nonneg (fun y _ => pos x y))).mp t i (Finset.mem_univ i)
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => pos i y)).mp row j (Finset.mem_univ j)
  refine ⟨z,?_⟩
  intro i
  by_contra hne
  have e (a : Fin 5) : s a i = 0 := by
    by_contra hn
    exact mul_ne_zero (mul_ne_zero hn hne) hn (z a i i)
  have t := hs.2 i
  simp [e] at t
