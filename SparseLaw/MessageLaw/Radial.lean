module

public import SparseLaw.MessageLaw.Neighborhood
public import SparseLaw.MessageLaw.Change

@[expose] public section


/-! # Stability of the radial statistic under changes of both input laws -/

noncomputable section
namespace SparseLaw.MessageLaw

def radial (q : ℝ) (S U : FiniteLaw) :=
  S.E (fun s => U.E (fun u => q / (q + u*s)))

private def radialJet (q : ℝ) (hq : 0 < q) (U : FiniteLaw) : Jet where
  val s := U.E (fun u => q / (q + u*s))
  slope s := U.E (fun u => -u*q / (q + u*s)^2)
  curv s := U.E (fun u => 2*u^2*q / (q + u*s)^3)
  first s hs := by
    apply U.hasDeriv (F := fun t u => q / (q + u*t))
    intro u hu
    have h := ((hasDerivAt_id' s).const_mul u).const_add q
    have hd : 0 < q + u*s := by positivity
    convert (hasDerivAt_const s q).div h hd.ne' using 1
    ring
  second s hs := by
    apply U.hasDeriv (F := fun t u => -u*q / (q + u*t)^2)
    intro u hu
    have h := ((hasDerivAt_id' s).const_mul u).const_add q
    have hd : 0 < q + u*s := by positivity
    convert (hasDerivAt_const s (-u*q)).div (h.pow 2) (pow_pos hd 2).ne' using 1
    norm_num
    field_simp

private lemma radial_bound {l M q : ℝ} (hl : 0 < l) (hM : 0 < M) (hq : l ≤ q)
    (U : FiniteLaw) (hu : U.E (fun x => x^2) ≤ M) :
    (radialJet q (hl.trans_le hq) U).Bound (1 + 2/l^2*M) := by
  intro s hs
  have hp := hl.trans_le hq
  have hb : U.E (fun u => 1 + 2/l^2*u^2) ≤ 1 + 2/l^2*M := by
    rw [U.add (fun _ => 1) (fun u => 2/l^2*u^2), U.const, U.mul _ (fun u => u^2)]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hu (by positivity)) _
  have hd (u : ℝ) (hu' : 0 ≤ u) (k : ℕ) : q*l^k ≤ (q + u*s)^(k+1) := by
    have h : q ≤ q + u*s := le_add_of_nonneg_right (by positivity)
    rw [pow_succ']
    exact mul_le_mul h (pow_le_pow_left₀ hl.le (hq.trans h) k) (by positivity) (by positivity)
  constructor
  · refine le_trans (U.abs_le ?_) (hb.trans (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right hs)))
    intro u h
    rw [neg_mul, neg_div, abs_neg, abs_of_nonneg (by positivity : 0 ≤ u*q/(q+u*s)^2)]
    calc
      _ ≤ u/l := by
        rw [div_le_div_iff₀ (by positivity) hl, mul_assoc]
        simpa only [pow_one] using mul_le_mul_of_nonneg_left (hd u h 1) h
      _ ≤ 1 + 2/l^2*u^2 := by
        field_simp
        nlinarith [sq_nonneg (l-u)]
  · refine le_trans (U.abs_le ?_) hb
    intro u h
    rw [abs_of_nonneg (by positivity : 0 ≤ 2*u^2*q/(q+u*s)^3)]
    apply le_add_of_nonneg_of_le zero_le_one
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hd u h 2) (by positivity)

private lemma radial_comm (q : ℝ) (S U : FiniteLaw) : radial q S U = radial q U S := by
  unfold radial
  rw [S.swap U (fun s u => q / (q + u*s))]
  exact U.congr fun u _ => S.congr fun s _ => by rw [mul_comm u s]

theorem radial_lip {l M : ℝ} (hl : 0 < l) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, l ≤ q → ∀ S U R : FiniteLaw,
      S.E (fun x => x^2) ≤ M → U.E (fun x => x^2) ≤ M → R.E (fun x => x^2) ≤ M →
      |radial q S U - radial q R R| ≤ C * (disc S R + disc U R) := by
  have hc : 0 < 1 + 2/l^2*M := by positivity
  refine ⟨_, hc, ?_⟩
  intro q hq S U R _ hu hr
  rw [mul_add]
  refine (abs_sub_le _ (radial q R U) _).trans (add_le_add ?_ ?_)
  · exact action_le (P := S) (Q := R) hc (radial_bound hl hM hq U hu)
  · rw [radial_comm q R U]
    exact action_le (P := U) (Q := R) hc (radial_bound hl hM hq R hr)

theorem radial_change (D : Bounds) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {L : ListParams n} {q δ H m : ℝ} {P : FiniteLaw},
      Center D q L P δ → ∀ {X Y : Marks n},
      Near D H m L P δ X → Near D H m L P δ Y →
      |radial q (X.input L) (Y.input L) - radial q (base L P) (base L P)| ≤
        C * (disc (X.law L) P + disc (Y.law L) P + 1/n) := by
  obtain ⟨C,hc,h⟩ := radial_lip D.lp D.Mp
  obtain ⟨B,hb,b⟩ := blend_disc D.d D.M D.hd D.Mp
  refine ⟨C*(2*B), by positivity, ?_⟩
  intro n L q δ H m P r X Y hx hy
  have one : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have input (Z : Marks n) (hz : Near D H m L P δ Z) : D.Input (Z.input L) := by
    simpa only [Marks.mix, Marks.input, ListParams.blend_one] using (hz.path 1 one).1
  have change (Z : Marks n) (hz : Near D H m L P δ Z) :
      disc (Z.input L) (base L P) ≤ B*(disc (Z.law L) P + 1/n) := by
    simpa only [ListParams.blend_one] using!
      b L r.degree r.width P Z.X Z.nn r.mark.second hz.second 1 one
  refine (h q r.low _ _ _ (input X hx).second (input Y hy).second r.input.second).trans ?_
  rw [mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ hc.le
  refine (add_le_add (change X hx) (change Y hy)).trans ?_
  linarith only [mul_nonneg hb.le (add_nonneg (disc_nonneg (X.law L) P)
    (disc_nonneg (Y.law L) P))]

end SparseLaw.MessageLaw
