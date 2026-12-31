module

public import SparseLaw.MessageLaw.Regular

@[expose] public section


/-! # Uniform pinning and the saving from subtracting a common trace -/

noncomputable section
namespace SparseLaw.MessageLaw
open Loss (ind)

private lemma interval_mass {H m R M : ℝ} {S : FiniteLaw}
    (hR : 0 < R) (hM : 2*M ≤ R*m) (h : Large H m S) (mean : S.E id ≤ M) :
    m/2 ≤ S.E (fun x => ind (H ≤ x ∧ x ≤ R)) := by
  have e : S.E (fun x => R * (ind (H ≤ x) - ind (H ≤ x ∧ x ≤ R))) ≤ S.E id := by
    apply S.mono
    intro x hx
    by_cases h₁ : H ≤ x
    · by_cases h₂ : x ≤ R
      · simpa [ind, h₁, h₂] using hx
      · simpa [ind, h₁, h₂] using (le_of_not_ge h₂)
    · simpa [ind, h₁] using hx
  rw [S.mul, S.sub] at e
  apply le_of_mul_le_mul_left _ hR
  unfold Large at h
  linarith only [e, mean, hM, mul_le_mul_of_nonneg_left h hR.le]

private lemma out_small {q x y r : ℝ} (hq : 0 < q) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hr : 0 < r) (h : 1/r ≤ y) : out q x y ≤ r := by
  apply (div_le_iff₀ (by positivity : 0 < q + y*x)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hr).mp h) hx, mul_pos hr hq]

theorem Bounds.pin_mass (D : Bounds) {r : ℝ} (hr : 0 < r) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ m T : ℝ, 0 < m → 1 ≤ T →
      ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ {q : ℝ} {P S U : FiniteLaw},
        D.Row q P S U → Large H m S → Large H m U → ∀ t : ℝ, 0 ≤ t → t ≤ T →
        ∀ o : Bool, η ≤ pin D.d q S U r t o := by
  let H := max 1 (1/r)
  refine ⟨H, le_max_left _ _, ?_⟩
  intro m T hm hT
  have hd := D.dp
  have hl := D.lp
  have hM := D.Mp
  let R := 2*D.M/m
  have hR : 0 < R := by unfold R; positivity
  have hRM : 2*D.M ≤ R*m := (div_le_iff₀ hm).mp le_rfl
  let I := fun x : ℝ => ind (H ≤ x ∧ x ≤ R)
  let L := 1 + R*(R+T/D.d)
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hL : 0 < L := by unfold L; positivity
  let c := D.l/(D.d*L^2)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨min 1 (D.d * ((c * (m/2)) * (m/2))), by positivity, min_le_left _ _, ?_⟩
  intro q P S U row hS hU t ht ht' o
  have hq := hl.trans_le row.low
  have eS : m/2 ≤ S.E I := interval_mass hR hRM hS row.left.mean
  have eU : m/2 ≤ U.E I := interval_mass hR hRM hU row.right.mean
  apply (min_le_right _ _).trans
  apply mul_le_mul_of_nonneg_left _ hd.le
  calc
    _ ≤ (c * U.E I) * S.E I :=
      mul_le_mul (mul_le_mul_of_nonneg_left eU hc.le) eS (by positivity)
        (mul_nonneg hc.le ((by positivity : 0 ≤ m/2).trans eU))
    _ = S.E (fun s => U.E (fun u => (I s * c) * I u)) := by
      simp only [U.mul, mul_comm (I _) c, mul_assoc, mul_comm (I _) (U.E I), S.mul]
    _ ≤ _ := by
      apply S.mono
      intro s hs
      apply U.mono
      intro u hu
      have ha := a_nonneg hd hq s u t
      have hb := b_nonneg hd q s u t
      by_cases h : (H ≤ s ∧ s ≤ R) ∧ (H ≤ u ∧ u ≤ R)
      · simp only [I, ind, ite_eq_left h.1, ite_eq_left h.2, one_mul, mul_one]
        have hD : q + u*(s+t/D.d) ≤ L :=
          add_le_add row.high (mul_le_mul h.2.2
            (add_le_add h.1.2 (div_le_div_of_nonneg_right ht' hd.le)) (by positivity) hR.le)
        have hsq := pow_le_pow_left₀ (by positivity) hD 2
        have hmin : 1/r ≤ H := le_max_right _ _
        cases o
        · have hB : B D.d q s u t ≤ r :=
            out_small hq hu (by positivity) hr
              ((hmin.trans h.1.1).trans (le_add_of_nonneg_right (by positivity)))
          have hu1 : 1 ≤ u := (le_max_left _ _).trans h.2.1
          simp only [Bool.false_eq_true, ↓reduceIte, ite_eq_left hB, mul_one]
          unfold b B out c
          rw [mul_comm (s+t/D.d) u, div_pow, div_div, mul_comm D.d]
          exact div_le_div₀ (sq_nonneg u) (D.hl'.le.trans (one_le_pow₀ hu1))
            (by positivity) (mul_le_mul_of_nonneg_right hsq hd.le)
        · have hA : A D.d q s u t ≤ r :=
            out_small hq (by positivity) hu hr (hmin.trans h.2.1)
          simp only [↓reduceIte, ite_eq_left hA, mul_one]
          exact div_le_div₀ hq.le row.low (by positivity) (mul_le_mul_of_nonneg_left hsq hd.le)
      · have hz : I s = 0 ∨ I u = 0 := by
          by_cases h' : H ≤ s ∧ s ≤ R
          · exact Or.inr (ite_eq_right fun h'' => h ⟨h', h''⟩)
          · exact Or.inl (ite_eq_right h')
        rcases hz with hz | hz <;> simp only [hz, zero_mul, mul_zero, ind] <;>
          split_ifs <;> positivity

private lemma trace_bound {x r C : ℝ} {f u : ℝ → ℝ} (hx : 0 ≤ x)
    (hf : ∀ y, 0 ≤ y → |f y| ≤ u y)
    (save : ∀ y, 0 ≤ y → y ≤ r → |f y - f 0| + C ≤ u y) :
    |f x - ind (x ≤ r) * f 0| ≤ u x - ind (x ≤ r) * C := by
  by_cases h : x ≤ r
  · simpa [ind, h] using (le_sub_iff_add_le.mpr (save x hx h))
  · simpa [ind, h] using hf x hx

private lemma weighted_bound {a b x y X Y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : |x| ≤ X) (hy : |y| ≤ Y) : |a*x + b*y| ≤ a*X + b*Y := by
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

private lemma partial_trace {x y z p η C : ℝ} (hη : 0 ≤ η) (hp : η ≤ p)
    (h : |x| ≤ y) (full : |x - p*z| ≤ y - p*C) :
    |x - η*z| ≤ y - η*C := by
  have slope (w v : ℝ) (h₀ : w ≤ y) (h₁ : w + p*v ≤ y) : w + η*v ≤ y := by
    rcases le_total 0 v with hv | hv
    · exact (add_le_add_right (mul_le_mul_of_nonneg_right hp hv) _).trans h₁
    · exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hη hv)).trans h₀
  rw [abs_le] at h full ⊢
  constructor
  · linarith only [slope (-x) (C+z) (by linarith only [h.1]) (by linarith only [full.1])]
  · linarith only [slope x (C-z) h.2 (by linarith only [full.2])]

theorem pin_saving {d q r t η C : ℝ} {S U : FiniteLaw} {u f g : ℝ → ℝ}
    (hd : 0 < d) (hq : 0 < q) (ht : 0 ≤ t) (hη : 0 ≤ η) (hC : 0 ≤ C) (o : Bool)
    (mass : η ≤ pin d q S U r t o)
    (hf : ∀ x, 0 ≤ x → |f x| ≤ u x) (hg : ∀ x, 0 ≤ x → |g x| ≤ u x)
    (save : ∀ x, 0 ≤ x → x ≤ r →
      |(if o then f x else g x) - (if o then f 0 else g 0)| + C ≤ u x) :
    |K d q S U f g t - η*(if o then f 0 else g 0)| ≤ K d q S U u u t - η*C := by
  rw [← abs_of_nonneg hC] at save ⊢
  apply partial_trace hη mass
  · unfold K
    rw [abs_mul, abs_of_pos hd]
    apply mul_le_mul_of_nonneg_left _ hd.le
    exact S.abs_le fun s hs => U.abs_le fun v hv =>
      weighted_bound (a_nonneg hd hq s v t) (b_nonneg hd q s v t)
        (hf _ (A_nonneg hd hq hs hv ht)) (hg _ (B_nonneg hd hq hs hv ht))
  unfold K pin
  rw [mul_assoc d, mul_assoc d, ← mul_sub, ← mul_sub, abs_mul, abs_of_pos hd]
  apply mul_le_mul_of_nonneg_left _ hd.le
  rw [mul_comm (S.E _) (if o then _ else _), mul_comm (S.E _) |C|,
    ← S.mul, ← S.mul, ← S.sub, ← S.sub]
  apply S.abs_le
  intro s hs
  rw [← U.mul, ← U.mul, ← U.sub, ← U.sub]
  apply U.abs_le
  intro v hv
  have hA := A_nonneg hd hq hs hv ht
  have hB := B_nonneg hd hq hs hv ht
  have ha := a_nonneg hd hq s v t
  have hb := b_nonneg hd q s v t
  cases o <;> simp only [Bool.false_eq_true, ↓reduceIte] at save ⊢
  · have e := weighted_bound ha hb (hf _ hA) (trace_bound hB hg save)
    convert e using 1
    · congr 1
      ring
    · ring
  · have e := weighted_bound ha hb (trace_bound hA hf save) (hg _ hB)
    convert e using 1
    · congr 1
      ring
    · ring

end SparseLaw.MessageLaw
