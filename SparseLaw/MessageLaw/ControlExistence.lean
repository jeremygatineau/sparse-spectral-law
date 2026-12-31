module

public import SparseLaw.MessageLaw.Control
public import SparseLaw.MessageLaw.Curvature
public import SparseLaw.MessageLaw.Value

@[expose] public section


/-! # One choice of constants for the linear inverse and the fourth sum -/

noncomputable section
namespace SparseLaw.MessageLaw
namespace Bounds

variable {D : Bounds} {P : FiniteLaw} {δ c x y t β : ℝ}

lemma Mark.weight_bound (h : D.Mark P) (hδ : 0 < δ) (ht : 0 ≤ t) :
    c ≤ weight D.d P δ c t ∧ weight D.d P δ c t ≤ D.M/δ + c := by
  unfold weight
  have hW := W_nonneg D.d P t
  refine ⟨le_add_of_nonneg_left (by positivity), add_le_add_left ?_ _⟩
  exact div_le_div₀ D.Mp.le ((W_le D.dp P ht).trans h.upper) hδ (le_add_of_nonneg_left ht)

lemma Mark.weight_lip (h : D.Mark P) (hδ : 0 < δ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |weight D.d P δ c x - weight D.d P δ c y| ≤
      (2/D.d*D.M/δ + D.M/δ^2)*|x-y| := by
  have px := add_pos_of_nonneg_of_pos hx hδ
  have py := add_pos_of_nonneg_of_pos hy hδ
  have hW := W_nonneg D.d P y
  have e : weight D.d P δ c x - weight D.d P δ c y =
      (W D.d P x-W D.d P y)/(x+δ) + W D.d P y*(y-x)/((x+δ)*(y+δ)) := by
    unfold weight
    field_simp
    ring
  rw [e, add_mul (_ / δ) (_ / δ^2)]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos px, div_mul_eq_mul_div]
    exact div_le_div₀ ((abs_nonneg _).trans (h.lip hx hy)) (h.lip hx hy) hδ
      (le_add_of_nonneg_left hx)
  · rw [abs_div, abs_of_pos (mul_pos px py), abs_mul, abs_of_nonneg hW, abs_sub_comm y x,
      div_mul_eq_mul_div]
    have := D.Mp
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right ((W_le D.dp P hy).trans h.upper)
      (abs_nonneg _)) (by positivity)
      (by rw [sq]; gcongr <;> linarith)

private lemma factor {g M : ℝ} (hg : 0 < g) (hM : 0 < M) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ x v : ℝ, 0 ≤ v → x ≤ M*v → x-g*v ≤ ρ*x := by
  obtain ⟨ρ,h,h'⟩ := exists_between (show max 0 (1-g/M) < 1 by
    exact max_lt one_pos (sub_lt_self _ (div_pos hg hM)))
  obtain ⟨a,b⟩ := max_lt_iff.mp h
  refine ⟨ρ,a,h',fun x v hv h => ?_⟩
  have l : (1-ρ)*M ≤ g := (le_div_iff₀ hM).mp (by linarith)
  linarith only [mul_le_mul_of_nonneg_right l hv,
    mul_le_mul_of_nonneg_left h (sub_pos.mpr h').le]

private lemma weaken {d q ε e : ℝ} {P S U : FiniteLaw} (h : Subinvariant d q ε P S U)
    (he : ε ≤ e) : Subinvariant d q e P S U :=
  fun t ht => (h t ht).trans (add_le_add_right he _)

end Bounds
namespace Bounds

/-- First fix the size of the derivative budget, then the input threshold
for the pin. The amount of probability above this threshold can be arbitrarily
small, provided it is uniform. -/
theorem control (D : Bounds) : ∃ H : ℝ, 1 ≤ H ∧ ∀ m : ℝ, 0 < m → Nonempty (Control D H m) := by
  have hM := D.Mp
  have hd := D.dp
  obtain ⟨δ,c,ε₀,κ,hδ,hc,hε₀,hκ,curv⟩ := D.curvature
  obtain ⟨R,hR,rest⟩ := response_curv D.hd D.lp hM (by positivity : 0 < D.M+1)
  let N := (R+1)/κ
  have hN : 0 < N := by unfold N; positivity
  have eN : N*κ = R+1 := div_mul_cancel₀ _ hκ.ne'
  let B := N*(D.M/δ+c)
  have hB : 0 < B := by unfold B; positivity
  let w (P : FiniteLaw) := fun x => N*weight D.d P δ c x
  have ws {P : FiniteLaw} (hp : D.Mark P) {x : ℝ} (hx : 0 ≤ x) :
      N*c ≤ w P x ∧ w P x ≤ B := by
    obtain ⟨h,h'⟩ := hp.weight_bound (c := c) hδ hx
    exact ⟨mul_le_mul_of_nonneg_left h hN.le, mul_le_mul_of_nonneg_left h' hN.le⟩
  obtain ⟨H,hH,pick⟩ := D.slope_gap hB
  refine ⟨H,hH,?_⟩
  intro m hm
  obtain ⟨β,η,ε,γ,hβ,hβ',hε,hγ,slope⟩ := pick m hm
  let lo := min β (N*c)
  let lip := N*(2/D.d*D.M/δ+D.M/δ^2)
  let hi := max (D.M+1) (max B lip)
  have low : 0 < lo := lt_min hβ (by positivity)
  have high : 0 < hi := (by positivity : 0 < D.M+1).trans_le (le_max_left _ _)
  have large : B ≤ hi := (le_max_left _ _).trans (le_max_right _ _)
  let u := fun P => value D.d P β
  obtain ⟨ρ,hρ,hρ',gap⟩ := factor (lt_min hγ one_pos) high
  have pay {q : ℝ} {P S U : FiniteLaw} (r : D.Row q P S U)
      (s : Subinvariant D.d q (min ε₀ ε) P S U) (t : ℝ) (ht : 0 ≤ t) :
      K₂ D.d q S U (w P) t + R ≤ ρ*w P t := by
    have cut := mul_le_mul_of_nonneg_left (curv r (weaken s (min_le_left _ _)) t ht) hN.le
    have f := gap (w P t) 1 zero_le_one (by simpa only [mul_one] using (ws r.mark ht).2.trans large)
    unfold w at *
    rw [K₂_scale]
    linarith only [cut,f,eN,min_le_right γ (1:ℝ)]
  refine ⟨⟨min ε₀ ε,η,ρ,lo,hi,u,w,lt_min hε₀ hε,hρ,hρ',low,high,?_,?_,?_,?_⟩⟩
  · intro P hp
    refine ⟨low,fun x hx => ⟨?_,(min_le_right _ _).trans (ws hp hx).1⟩,fun x hx =>
      ⟨(hp.value_le hβ' hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by unfold linear; positivity)),
        (ws hp hx).2.trans large⟩⟩
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity : 0 ≤ 1+x)).trans
      (le_add_of_nonneg_left (W_nonneg _ _ _))
  · intro P hp x y hx hy
    unfold w
    rw [← mul_sub, abs_mul, abs_of_pos hN]
    refine (mul_le_mul_of_nonneg_left (hp.weight_lip hδ hx hy) hN.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_right B lip).trans (le_max_right _ _)) (abs_nonneg _)
  · intro q P S U r s t ht
    exact (le_add_of_nonneg_right hR.le).trans (pay r s t ht)
  · intro q P S U r s largeS largeU F G o hf hg t ht
    have narrow {J : Jet} (h : J.Controls (u P) (w P)) :
        J.Controls (u P) (fun _ => B) :=
      fun x hx => ⟨(h x hx).1, (h x hx).2.trans (ws r.mark hx).2⟩
    have wide {J : Jet} (h : J.Controls (u P) (w P)) :
        J.Controls (fun x => (D.M+1)*(1+x)) (w P) :=
      fun x hx => ⟨(h x hx).1.trans (r.mark.value_le hβ' hx), (h x hx).2⟩
    constructor
    · simp only [Jet.sub, Jet.scale, Jet.plain, mul_one, response_slope]
      have lt : 0 ≤ linear t := by unfold linear; positivity
      refine (slope r (weaken s (min_le_right _ _)) largeS largeU F G o
        (narrow hf) (narrow hg) t ht).trans ?_
      exact (sub_le_sub_left (mul_le_mul_of_nonneg_right (min_le_left _ _) lt) _).trans
        (gap _ _ lt ((r.mark.value_le hβ' ht).trans (mul_le_mul_of_nonneg_right
          (le_max_left _ _) lt)))
    · simp only [Jet.sub, Jet.scale, Jet.plain, mul_zero, sub_zero]
      exact (rest q r.low S U r.right.fourth t ht F G (w P) (wide hf) (wide hg)).trans
        (pay r s t ht)

end Bounds

end SparseLaw.MessageLaw
