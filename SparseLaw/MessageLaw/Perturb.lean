module

public import SparseLaw.MessageLaw.Weight
public import SparseLaw.MessageLaw.Smooth
public import SparseLaw.MessageLaw.Super

@[expose] public section


/-! # Stability of the list supersolution under weak perturbations -/

noncomputable section
namespace SparseLaw.MessageLaw.Bounds

private lemma transfer (D : Bounds) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {q : ℝ} (hq : D.l ≤ q) {R P : FiniteLaw}, D.Input R →
      disc (update q (D.lp.trans_le hq) R R) P ≤ δ →
      ∀ t, 0 ≤ t → W D.d (update q (D.lp.trans_le hq) R R) t ≤ W D.d P t + ε := by
  have hl := D.lp
  have hm := D.Mp
  have hd := D.dp
  let H := 2*D.M/(ε*D.l^2)
  have hh : 0 < H := by unfold H; positivity
  obtain ⟨δ,hδ,test⟩ := bounded_lipschitz_test hh zero_lt_one (half_pos hε)
  refine ⟨δ,hδ,?_⟩
  intro q hq R P hr hdisc t ht
  let Q := update q (D.lp.trans_le hq) R R
  let f := fun x : ℝ => x/(1+t*x/D.d)^2
  let g := fun x => min (f x) H
  have hf (x : ℝ) (hx : 0 ≤ x) : 0 ≤ f x ∧ f x ≤ x :=
    ⟨by unfold f; positivity, div_le_self hx (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))⟩
  have cmp := test Q P hdisc g (fun x hx => by
    rw [abs_of_nonneg (le_min (hf x hx).1 hh.le)]
    exact min_le_right _ _) (fun x y hx hy => by
      rw [one_mul]
      exact le_trans (by simpa [Real.dist_eq, g] using
        (LipschitzWith.id.min_const H).dist_le_mul (f x) (f y) :
          |g x - g y| ≤ |f x - f y|) (W_mark_lip hd ht hx hy))
  have err : Q.E f - Q.E g ≤ ε/2 := by
    rw [← Q.sub]
    change R.E (fun x => R.E (fun y => f (out q x y) - g (out q x y))) ≤ _
    refine (R.mono (g := fun x => (ε/(2*D.M))*x^2) fun x hx => R.le fun y hy => ?_).trans ?_
    · have ho := out_nonneg (hl.trans_le hq) hx hy
      have hu := (hf _ ho).2.trans ((out_le (hl.trans_le hq) hx hy).trans
        (div_le_div_of_nonneg_left hx hl hq))
      unfold g
      rcases le_total (f (out q x y)) H with h|h
      · rw [min_eq_left h, sub_self]
        positivity
      rw [min_eq_right h]
      refine (sub_le_self _ hh.le).trans (hu.trans ?_)
      have z := h.trans hu
      unfold H at z
      field_simp at z ⊢
      nlinarith [mul_le_mul_of_nonneg_right z hx]
    · rw [R.mul]
      exact (mul_le_mul_of_nonneg_left hr.second (by positivity : 0 ≤ ε/(2*D.M))).trans_eq
        (by field_simp)
  change Q.E f ≤ P.E f + ε
  have hg : P.E g ≤ P.E f := P.mono fun _ _ => min_le_left _ _
  linarith only [err,hg,(abs_le.mp cmp).2]

private lemma average_test (D : Bounds) {C ε : ℝ} (hc : 0 < C) (he : 0 < ε) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ L : ℝ, 0 < L → ∃ δ : ℝ, 0 < δ ∧ ∀ X Y Z : FiniteLaw,
      D.Input X → D.Input Y → D.Input Z → disc X Y ≤ δ →
      ∀ F : ℝ → ℝ → ℝ,
      (∀ x y, 0 ≤ x → 0 ≤ y → |F x y| ≤ C*(1+y^2)*(1+x^2)) →
      (∀ x y z, x ∈ Set.Icc 0 H → y ∈ Set.Icc 0 H → z ∈ Set.Icc 0 H →
        |F x z - F y z| ≤ L*|x-y|) →
      |Z.E (fun z => X.E (fun x => F x z)) - Z.E (fun z => Y.E (fun x => F x z))| ≤ ε := by
  have hm := D.Mp
  let N := max 1 (8*C*(1+D.M)*D.M/ε)
  have hn : 1 ≤ N := le_max_left _ _
  have np := zero_lt_one.trans_le hn
  obtain ⟨R,hr,t⟩ := weak_test (B := C*(1+N^2)) (by positivity) hm (half_pos he)
  refine ⟨max R N,hr.trans (le_max_left _ _),?_⟩
  intro L hL
  obtain ⟨δ,hδ,test⟩ := t L hL
  refine ⟨δ,hδ,?_⟩
  intro X Y Z hx hy hz hd F hb hl
  rw [← Z.sub]
  refine (Z.abs_le (g := fun z => ε/2 + (ε/(2*D.M))*z^4) fun z h => ?_).trans ?_
  · rcases le_total z N with hz'|hz'
    · refine le_add_of_le_of_nonneg (test X Y hx.fourth hy.fourth hd (fun x => F x z)
        (fun x hx' => (hb x z hx' h).trans (by gcongr)) ?_) (by positivity)
      exact fun x y a b => hl x y z ⟨a.1,a.2.trans (le_max_left _ _)⟩
        ⟨b.1,b.2.trans (le_max_left _ _)⟩ ⟨h,hz'.trans (le_max_right _ _)⟩
    have bound (V : FiniteLaw) (hv : D.Input V) :
        |V.E (fun x => F x z)| ≤ C*(1+z^2)*(1+D.M) := by
      refine (V.abs_le fun x a => hb x z a h).trans ?_
      rw [V.mul,V.add,V.const]
      gcongr
      exact hv.second
    refine le_add_of_nonneg_of_le (by positivity) ((abs_sub _ _).trans
      ((add_le_add (bound X hx) (bound Y hy)).trans ?_))
    have h1 := hn.trans hz'
    have h2 := one_le_pow₀ (n := 2) h1
    have h3 := (div_le_iff₀ he).mp ((le_max_right _ _).trans hz' :
      8*C*(1+D.M)*D.M/ε ≤ z)
    have h4 : 8*C*(1+D.M)*D.M ≤ z^2*ε :=
      h3.trans (mul_le_mul_of_nonneg_right (by nlinarith) he.le)
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right h4 (sq_nonneg z),
      mul_le_mul_of_nonneg_left h2 (show 0 ≤ C*(1+D.M)*D.M by positivity)]
  · rw [Z.add,Z.const,Z.mul]
    have a := mul_le_mul_of_nonneg_left hz.fourth (by positivity : 0 ≤ ε/(2*D.M))
    rw [show ε/(2*D.M)*D.M = ε/2 by field_simp] at a
    linarith only [a]

/-- Simultaneous value and difference bounds on two evaluations. -/
private structure Close (ρ C x y : ℝ) : Prop where
  x0 : 0 ≤ x
  y0 : 0 ≤ y
  xC : x ≤ C
  yC : y ≤ C
  diff : |x-y| ≤ C*ρ

namespace Close
variable {ρ C E x y u v : ℝ}

private lemma fixed (hr : 0 ≤ ρ) (hx : 0 ≤ x) (h : x ≤ C) : Close ρ C x x :=
  ⟨hx,hx,h,h,by rw [sub_self,abs_zero]; exact mul_nonneg (hx.trans h) hr⟩

private lemma plus (h : Close ρ C x y) (g : Close ρ E u v) :
    Close ρ (C+E) (x+u) (y+v) := by
  refine ⟨add_nonneg h.x0 g.x0,add_nonneg h.y0 g.y0,add_le_add h.xC g.xC,
    add_le_add h.yC g.yC,?_⟩
  rw [add_sub_add_comm,add_mul]
  exact (abs_add_le _ _).trans (add_le_add h.diff g.diff)

private lemma times (h : Close ρ C x y) (g : Close ρ E u v) :
    Close ρ (2*C*E) (x*u) (y*v) := by
  have hc := h.x0.trans h.xC
  have he := g.x0.trans g.xC
  have a : C*E ≤ 2*C*E := by nlinarith
  refine ⟨mul_nonneg h.x0 g.x0,mul_nonneg h.y0 g.y0,
    (mul_le_mul h.xC g.xC g.x0 hc).trans a,(mul_le_mul h.yC g.yC g.y0 hc).trans a,?_⟩
  rw [show x*u-y*v = (x-y)*u+y*(u-v) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg g.x0,abs_of_nonneg h.y0]
  exact (add_le_add (mul_le_mul h.diff g.xC g.x0 ((abs_nonneg _).trans h.diff))
    (mul_le_mul h.yC g.diff (abs_nonneg _) hc)).trans_eq (by ring)

private lemma recip {l : ℝ} (hl : 0 < l) (a : l ≤ x) (b : l ≤ y)
    (h : Close ρ C x y) : Close ρ (l⁻¹+C/l^2) x⁻¹ y⁻¹ := by
  have hx := hl.trans_le a
  have hy := hl.trans_le b
  have hc := h.x0.trans h.xC
  have hr : 0 ≤ ρ := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h.diff) (hx.trans_le h.xC)
  refine ⟨by positivity,by positivity,
    le_add_of_le_of_nonneg (inv_anti₀ hl a) (by positivity),?_ ,?_⟩
  · exact le_add_of_le_of_nonneg (inv_anti₀ hl b) (by positivity)
  rw [inv_sub_inv hx.ne' hy.ne',abs_div,abs_of_pos (mul_pos hx hy),abs_sub_comm y x,add_mul]
  refine le_add_of_nonneg_of_le (by positivity) ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div₀ ((abs_nonneg _).trans h.diff) h.diff (by positivity) (by rw [sq]; gcongr)

private lemma mark {D : Bounds} {P : FiniteLaw} (hp : D.Mark P) (hr : 0 ≤ ρ)
    (h : Close ρ C x y) :
    Close ρ (D.M + 2/D.d*D.M*C) (W D.d P x) (W D.d P y) := by
  have hd := D.dp
  have hm := D.Mp
  have hc := h.x0.trans h.xC
  refine ⟨W_nonneg _ _ _,W_nonneg _ _ _,
    le_add_of_le_of_nonneg ((W_le hd P h.x0).trans hp.upper) (by positivity),
    le_add_of_le_of_nonneg ((W_le hd P h.y0).trans hp.upper) (by positivity),?_⟩
  rw [add_mul,mul_assoc (2/D.d*D.M)]
  exact le_add_of_nonneg_of_le (by positivity) ((hp.lip h.x0 h.y0).trans
    (mul_le_mul_of_nonneg_left h.diff (by positivity)))

end Close

private def integrand (D : Bounds) (q t : ℝ) (P : FiniteLaw) (s u : ℝ) :=
  a D.d q s u t * W D.d P (A D.d q s u t) +
  b D.d q s u t * W D.d P (B D.d q s u t)

private lemma compact (D : Bounds) {T H : ℝ} (ht : 0 < T) (hh : 1 ≤ H) :
    ∃ L : ℝ, 0 < L ∧ ∀ {q t : ℝ} {P : FiniteLaw}, D.l ≤ q → q ≤ 1 → D.Mark P →
      0 ≤ t → t ≤ T → ∀ s u x y, s ∈ Set.Icc 0 H → u ∈ Set.Icc 0 H →
        x ∈ Set.Icc 0 H → y ∈ Set.Icc 0 H →
        |D.integrand q t P s u - D.integrand q t P x y| ≤ L * (|s-x|+|u-y|) := by
  let I := D.d⁻¹
  let J := H + 2*T*I
  let V := D.l⁻¹+(1+2*H*J)/D.l^2
  let w := fun C => D.M + 2/D.d*D.M*C
  have hd := D.dp
  have hl := D.lp
  have hm := D.Mp
  have hH := zero_lt_one.trans_le hh
  refine ⟨2*(2*1*(2*I*(2*V*V)))*w (2*J*V) +
    2*(2*(2*(2*H*V)*(2*H*V))*I)*w (2*H*V), by unfold w V J I; positivity,?_⟩
  intro q t P hq hq' hp h0 hT s u x y hs hu hx hy
  let ρ := |s-x|+|u-y|
  have hr : 0 ≤ ρ := by unfold ρ; positivity
  have a₁ : Close ρ H s x :=
    ⟨hs.1,hx.1,hs.2,hx.2,(le_add_of_nonneg_right (abs_nonneg _)).trans (le_mul_of_one_le_left hr hh)⟩
  have b₁ : Close ρ H u y :=
    ⟨hu.1,hy.1,hu.2,hy.2,(le_add_of_nonneg_left (abs_nonneg _)).trans (le_mul_of_one_le_left hr hh)⟩
  have qi := Close.fixed hr (hl.le.trans hq) hq'
  have di := Close.fixed hr (inv_nonneg.mpr hd.le) le_rfl
  have j := a₁.plus ((Close.fixed hr h0 hT).times di)
  have v := Close.recip hl (hq.trans (le_add_of_nonneg_right (mul_nonneg b₁.x0 j.x0)))
    (hq.trans (le_add_of_nonneg_right (mul_nonneg b₁.y0 j.y0))) (qi.plus (b₁.times j))
  have m := b₁.times v
  have z := ((qi.times (di.times (v.times v))).times ((j.times v).mark hp hr)).plus
    (((m.times m).times di).times (m.mark hp hr))
  simpa only [integrand,a,b,A,B,out,mul_comm (s+t*D.d⁻¹) u,mul_comm (x+t*D.d⁻¹) y,
    div_eq_mul_inv,mul_inv_rev,sq, mul_comm (_ * _) D.d⁻¹,I,J,V,w,ρ] using z.diff

private lemma tail_bound (D : Bounds) {q t s u : ℝ} (P : FiniteLaw)
    (hq : 0 < q) (ht : 0 < t) (hs : 0 ≤ s) (hu : 0 ≤ u) :
    D.integrand q t P s u ≤ (D.d+D.d)/t := by
  have hd := D.dp
  have cmp (x c : ℝ) (hx : 0 ≤ x) (hc : c*t ≤ x) :
      c * W D.d P x ≤ D.d/t := by
    rw [le_div_iff₀ ht,mul_right_comm]
    refine (mul_le_mul_of_nonneg_right hc (W_nonneg _ _ _)).trans ?_
    rcases hx.eq_or_lt with h|h
    · rw [← h,zero_mul]
      exact hd.le
    rw [mul_comm]
    exact (le_div_iff₀ h).mp (W_tail hd P h)
  rw [add_div]
  unfold integrand
  refine add_le_add (cmp _ _ (A_nonneg hd hq hs hu ht.le) ?_)
    (cmp _ _ (B_nonneg hd hq hs hu ht.le) ?_)
  · unfold a A out
    field_simp
    rw [mul_comm (q*D.d) t]
    exact mul_le_mul (le_add_of_nonneg_left (by positivity))
      (le_add_of_nonneg_right (by positivity)) (by positivity) (by positivity)
  · unfold b
    rw [sq,mul_div_assoc,mul_assoc]
    refine mul_le_of_le_one_right (B_nonneg hd hq hs hu ht.le) ?_
    unfold B out
    field_simp
    exact le_add_of_nonneg_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hu)

private def cost (D : Bounds) := D.M/(D.d*D.l) + D.M/(D.l^2*D.d)

private lemma growth (D : Bounds) {q t s u : ℝ} {P : FiniteLaw}
    (hq : D.l ≤ q) (hp : D.Mark P) (ht : 0 ≤ t) (hs : 0 ≤ s) (hu : 0 ≤ u) :
    |D.integrand q t P s u| ≤ D.cost*(1+u^2)*(1+s^2) := by
  have hl := D.lp
  have hm := D.Mp
  have hd := D.dp
  have hq' := hl.trans_le hq
  have ha := a_nonneg hd hq' s u t
  have hb := b_nonneg hd q s u t
  have hA := A_nonneg hd hq' hs hu ht
  have hB := B_nonneg hd hq' hs hu ht
  unfold integrand
  rw [abs_of_nonneg (add_nonneg (mul_nonneg ha (W_nonneg _ _ _)) (mul_nonneg hb (W_nonneg _ _ _)))]
  refine (add_le_add (mul_le_mul (a_le hd hq' hs hu ht)
      ((W_le hd P hA).trans hp.upper) (W_nonneg _ _ _) (by positivity))
    (mul_le_mul_of_nonneg_left ((W_le hd P hB).trans hp.upper) hb)).trans ?_
  unfold b cost
  have v := (B_le hd hq' hs hu ht).trans (div_le_div_of_nonneg_left hu hl hq)
  calc
    _ ≤ 1/(D.d*D.l)*D.M + (u/D.l)^2/D.d*D.M := by gcongr
    _ = D.M/(D.d*D.l) + D.M/(D.l^2*D.d)*u^2 := by ring
    _ ≤ _ := by
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity)
        (le_add_of_nonneg_right (sq_nonneg s)))
      nlinarith only [show 0 ≤ D.M/(D.d*D.l)*u^2 by positivity,
        show 0 ≤ D.M/(D.l^2*D.d) by positivity]

/-- Approximate list inputs and an approximate fixed point give the same
supersolution inequality up to a uniform additive error on the half-line. -/
theorem subinvariant (D : Bounds) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} (L : ListParams n), L.d = D.d →
      ∀ {q : ℝ} {P S U : FiniteLaw} (r : D.Row q P S U),
      let R := L.list (fun _ => P)
      D.Input R → disc R S ≤ δ → disc R U ≤ δ →
      disc (update q (D.lp.trans_le r.low) R R) P ≤ δ → Subinvariant D.d q ε P S U := by
  have hd := D.dp
  have hl := D.lp
  have hm := D.Mp
  let T := D.d*(D.d+D.d)/ε
  have ht : 0 < T := by unfold T; positivity
  have hc : 0 < D.cost := by unfold cost; positivity
  obtain ⟨H,hh,tests⟩ := D.average_test hc (show 0 < ε/(4*D.d) by positivity)
  obtain ⟨C,hc',lip⟩ := D.compact ht hh
  obtain ⟨δ,hδ,test⟩ := tests C hc'
  obtain ⟨η,hη,transf⟩ := D.transfer (half_pos hε)
  refine ⟨min δ η,lt_min hδ hη,?_⟩
  intro n L e q P S U r R hr hs hu hp t h0
  have hq := D.lp.trans_le r.low
  rcases le_total T t with h|h
  · have tp := ht.trans_le h
    refine le_add_of_nonneg_of_le (W_nonneg _ _ _) ?_
    unfold K
    refine (mul_le_mul_of_nonneg_left (S.le fun s a => U.le fun u b =>
      D.tail_bound P hq tp a b) hd.le).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ tp,mul_comm ε]
    exact (div_le_iff₀ hε).mp h
  let F := D.integrand q t P
  have lip' := lip r.low r.high r.mark h0 h
  have left := test R S U hr r.left r.right (hs.trans (min_le_left _ _)) F
    (fun _ _ a b => D.growth r.low r.mark h0 a b) (fun x y z a b c => by
      simpa only [sub_self,abs_zero,add_zero] using lip' x z y z a c b c)
  have right := test R U R hr r.right hr (hu.trans (min_le_left _ _)) (fun u s => F s u)
    (fun s u a b => by
      rw [mul_right_comm]
      exact D.growth r.low r.mark h0 b a) (fun x y z a b c => by
      simpa only [sub_self,abs_zero,zero_add] using lip' z x z y c a c b)
  rw [← R.swap U F, ← S.swap U F] at left
  have sup := L.super P hq h0
  dsimp only at sup
  rw [e] at sup
  have endpt := transf r.low hr (hp.trans (min_le_right _ _)) t h0
  change D.d * S.E (fun s => U.E (F s)) ≤ _
  change D.d * R.E (fun s => R.E (F s)) ≤ W D.d (update q hq R R) t at sup
  have m := mul_le_mul_of_nonneg_left
    (add_le_add (abs_le.mp left).1 (abs_le.mp right).1) hd.le
  have cancel : D.d*(ε/(4*D.d)) = ε/4 := by field_simp
  linarith only [m,cancel,sup,endpt]

end SparseLaw.MessageLaw.Bounds
