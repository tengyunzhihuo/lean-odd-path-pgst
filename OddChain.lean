import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Tauto
/-!
# Pretty good state transfer on odd paths
A formal answer to Question 1 of arXiv:2609.16549v1.
Lean 4.22.0 and mathlib v4.22.0. Main result: OddPath.odd_order_pgst.
Only mathlib is imported. Both end edges have the same real transcendental weight.
The proof uses non-Archimedean valuations and Fourier approximation.
-/
noncomputable section

/-! ## 1. Continuous-time simultaneous approximation on a finite torus -/
section
open Set Topology
namespace OddPath

inductive Dies : (ℝ → ℂ) → Prop
  | zero : Dies (fun _ => 0)
  | step {f : ℝ → ℂ} (u : ℝ) (h : Dies (fun t => f t + f (t+u))) : Dies f

theorem Dies.shift {f} (h : Dies f) (u : ℝ) :
    Dies (fun t => f t + f (t+u)) := by
  induction h with
  | zero => simpa using Dies.zero
  | @step f v _ ih =>
    apply Dies.step v
    convert ih using 1
    funext t
    simp only
    rw [add_right_comm t u v]
    ring

theorem Dies.add {f g} (h : Dies f) (k : Dies g) : Dies (fun t => f t + g t) := by
  induction h generalizing g with
  | zero => simpa using k
  | @step f u _ ih =>
    apply Dies.step u
    convert ih (k.shift u) using 1
    funext t
    ring

theorem Dies.no_pos {f} (h : Dies f) : ¬ ∀ t, 0 < (f t).re := by
  induction h with
  | zero => simp
  | @step f u _ ih =>
    intro hp
    apply ih
    intro t
    exact add_pos (hp t) (hp (t+u))

variable {ι : Type} [Fintype ι]
abbrev Tor (ι : Type) := ι → Circle
def chi (k : ι → ℤ) (x : Tor ι) : Circle := ∏ i, x i ^ k i
def flow (a : ι → ℝ) (t : ℝ) : Tor ι := fun i => Circle.exp (t * a i)
def freq (a : ι → ℝ) (k : ι → ℤ) : ℝ := ∑ i, k i * a i

inductive Fourier : C(Tor ι, ℂ) → Prop
  | mono {f} (k : ι → ℤ) (c : ℂ) (e : ∀ x, f x = c * (chi k x : ℂ)) : Fourier f
  | plus {f g} (hf : Fourier f) (hg : Fourier g) : Fourier (f + g)

theorem Fourier.mul {f g : C(Tor ι, ℂ)} (hf : Fourier f) (hg : Fourier g) : Fourier (f*g) := by
  induction hf with
  | plus _ _ i j => rw [add_mul]; exact .plus i j
  | @mono f k c e =>
    induction hg with
    | plus _ _ i j => rw [mul_add]; exact .plus i j
    | @mono g l d h =>
      refine .mono (k+l) (c*d) fun x => ?_
      have E : chi (k+l) x = chi k x * chi l x := by
        simp [chi, zpow_add, Finset.prod_mul_distrib]
      rw [ContinuousMap.mul_apply, e, h, E, Circle.coe_mul]
      ring

def fourierAlg (ι : Type) [Fintype ι] : StarSubalgebra ℂ C(Tor ι, ℂ) where
  carrier := {f | Fourier f}
  mul_mem' := fun h k => Fourier.mul h k
  add_mem' := fun h k => Fourier.plus h k
  algebraMap_mem' := fun c => Fourier.mono 0 c fun x => by
    change c = c * (chi (0 : ι → ℤ) x : ℂ)
    simp [chi]
  star_mem' := by
    intro f h
    change Fourier f at h
    change Fourier (star f)
    induction h with
    | plus _ _ i j => rw [star_add]; exact .plus i j
    | @mono f k c e =>
      refine .mono (-k) (star c) fun x => ?_
      have E : chi (-k) x = (chi k x)⁻¹ := by simp [chi, Finset.prod_inv_distrib]
      rw [ContinuousMap.star_apply, e, E, Circle.coe_inv_eq_conj, star_mul, mul_comm]
      rfl

theorem fourierSep : (fourierAlg ι).SeparatesPoints := by
  classical
  intro x y h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  let p : C(Tor ι, ℂ) := ⟨fun z => (z i : ℂ), continuous_subtype_val.comp (continuous_apply i)⟩
  refine ⟨p, ⟨p, ?_, rfl⟩, fun e => hi (Circle.coe_injective e)⟩
  change Fourier p
  refine .mono (fun j => if i = j then 1 else 0) 1 fun z => ?_
  simp [p, chi, apply_ite]

omit [Fintype ι] in
theorem flow_add (a : ι → ℝ) (t u : ℝ) : flow a (t+u) = flow a t * flow a u := by
  ext i
  simp [flow, add_mul, Circle.exp_add]

theorem chi_mul (k : ι → ℤ) (x y : Tor ι) : chi k (x*y) = chi k x * chi k y := by
  simp [chi, mul_zpow, Finset.prod_mul_distrib]

theorem chi_flow (k : ι → ℤ) (a : ι → ℝ) (t : ℝ) :
    chi k (flow a t) = Circle.exp (t * freq a k) := by
  have e : ∀ (s : Finset ι), (∏ i ∈ s, Circle.exp (t*a i) ^ k i) =
      Circle.exp (t * ∑ i ∈ s, k i * a i) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      have Z : Circle.exp ((k i : ℝ) * (t*a i)) = Circle.exp (t*a i) ^ k i := by
        rw [← zsmul_eq_mul]
        exact Circle.expHom.map_zsmul (t*a i) (k i)
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, mul_add, Circle.exp_add, ← Z]
      ring_nf
  exact e Finset.univ

theorem dies_fourier {a : ι → ℝ} {b : Tor ι}
    (hc : ∀ k, freq a k = 0 → chi k b = 1) {f : C(Tor ι, ℂ)} (h : Fourier f) :
    Dies (fun t => f (b * flow a t) - f (flow a t)) := by
  induction h with
  | plus _ _ i j =>
    convert i.add j using 1
    funext t
    simp only [ContinuousMap.add_apply]
    ring
  | @mono f k c e =>
    by_cases h0 : freq a k = 0
    · simpa only [e, chi_mul, hc k h0, one_mul, sub_self] using
        (show Dies (fun _ => (0 : ℂ)) from Dies.zero)
    · let u := Real.pi / freq a k
      have hu : (chi k (flow a u) : ℂ) = -1 := by
        rw [chi_flow, show u * freq a k = Real.pi from div_mul_cancel₀ _ h0,
          Circle.coe_exp, Complex.exp_pi_mul_I]
      apply Dies.step u
      convert Dies.zero using 1
      funext t
      simp only [e, flow_add, chi_mul, Circle.coe_mul, hu]
      ring

theorem kronecker (a : ι → ℝ) (b : Tor ι)
    (hc : ∀ k, freq a k = 0 → chi k b = 1) : b ∈ closure (range (flow a)) := by
  classical
  by_contra hn
  let S := range (flow a)
  let D := range fun t => b * flow a t
  have hd : Disjoint (closure S) (closure D) := by
    refine Set.disjoint_left.mpr fun x hx hy => hn ?_
    have H : x / x ∈ closure D := by
      apply map_mem_closure (f := fun z : Tor ι × Tor ι => z.1 / z.2)
        (continuous_fst.div' continuous_snd) (x := (x,x)) (s := D ×ˢ S)
      · rw [closure_prod_eq]; exact ⟨hy,hx⟩
      · rintro ⟨_,_⟩ ⟨⟨t,rfl⟩,⟨u,rfl⟩⟩
        refine ⟨t-u, ?_⟩
        ext i
        simp [flow, sub_mul, Circle.exp_sub, mul_div_assoc]
    have h1 : (1 : Tor ι) ∈ closure D := by simpa using H
    have hb := map_mem_closure (f := fun z : Tor ι => b / z)
      (continuous_const.div' continuous_id) h1 (t := S) (by
        rintro _ ⟨t,rfl⟩
        refine ⟨-t, ?_⟩
        ext i
        simp [flow, Circle.exp_neg, div_eq_mul_inv, mul_comm])
    simpa using hb
  obtain ⟨g,h0,h1,_⟩ := exists_continuous_zero_one_of_isClosed isClosed_closure isClosed_closure hd
  let G : C(Tor ι, ℂ) := ⟨fun x => (g x : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
  have hg : G ∈ (fourierAlg ι).topologicalClosure := by
    rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ fourierSep]
    trivial
  change G ∈ closure (↑(fourierAlg ι) : Set C(Tor ι, ℂ)) at hg
  obtain ⟨f,hf,hfG⟩ := Metric.mem_closure_iff.mp hg (1/3) (by norm_num)
  have hb (x : Tor ι) : ‖G x - f x‖ < 1/3 := by
    rw [dist_eq_norm] at hfG
    exact lt_of_le_of_lt ((G-f).norm_coe_le_norm x) hfG
  apply (dies_fourier hc (show Fourier f from hf)).no_pos
  intro t
  have E : G (flow a t) = 0 := by
    have e : g (flow a t) = 0 := h0 (subset_closure (mem_range_self t))
    simp [G,e]
  have F : G (b * flow a t) = 1 := by
    have e : g (b * flow a t) = 1 := h1 (subset_closure (mem_range_self t))
    simp [G,e]
  have p := lt_of_le_of_lt (Complex.re_le_norm _) (hb (b * flow a t))
  have q := lt_of_le_of_lt (Complex.re_le_norm (-(G (flow a t) - f (flow a t)))) ((norm_neg _).trans_lt (hb _))
  simp only [E,F,Complex.sub_re,Complex.neg_re,Complex.zero_re,Complex.one_re] at p q ⊢
  linarith

end OddPath
end

/-! ## 2. A valuation at a transcendental frequency and separation of its pair -/
section
open Polynomial
namespace OddPath

abbrev Const := algebraicClosure ℚ ℂ
def Alg (x : ℂ) : Prop := x ∈ Const
theorem alg_iff {x : ℂ} : Alg x ↔ IsAlgebraic ℚ x := mem_algebraicClosure_iff
theorem alg_one : Alg 1 := Const.one_mem
theorem alg_zero : Alg 0 := Const.zero_mem
theorem Alg.add {a b : ℂ} (ha : Alg a) (hb : Alg b) : Alg (a+b) := Const.add_mem ha hb
theorem Alg.sub {a b : ℂ} (ha : Alg a) (hb : Alg b) : Alg (a-b) := Const.sub_mem ha hb
theorem Alg.mul {a b : ℂ} (ha : Alg a) (hb : Alg b) : Alg (a*b) := Const.mul_mem ha hb
theorem Alg.div {a b : ℂ} (ha : Alg a) (hb : Alg b) : Alg (a/b) := Const.div_mem ha hb
theorem Alg.pow {a : ℂ} (ha : Alg a) (n : ℕ) : Alg (a^n) := Const.pow_mem ha n
theorem Alg.neg {a : ℂ} (ha : Alg a) : Alg (-a) := Const.neg_mem ha
theorem Alg.inv {a : ℂ} (ha : Alg a) : Alg (a⁻¹) := Const.inv_mem ha
theorem alg_nat (n : ℕ) : Alg n := Const.natCast_mem n
theorem alg_int (n : ℤ) : Alg n := Const.intCast_mem n
theorem alg_two : Alg 2 := by simpa [one_add_one_eq_two] using alg_one.add alg_one
theorem alg_I : Alg Complex.I := alg_iff.mpr (IsAlgebraic.of_pow (n := 2) (by decide)
  (by rw [Complex.I_sq]; exact alg_iff.mp alg_one.neg))

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
def Triv (v : Valuation ℂ Γ) := ∀ {x}, Alg x → x ≠ 0 → v x = 1

theorem place {x : ℂ} (hx : ¬ Alg x) :
    ∃ A : ValuationSubring ℂ, Triv A.valuation ∧ A.valuation x < 1 := by
  have ht : Transcendental ℚ x := fun h => hx (alg_iff.mpr h)
  have hinj := transcendental_iff_injective.mp (ht.extendScalars Const)
  let P : Ideal Const[X] := Ideal.span {X}
  letI : P.IsPrime := (Ideal.span_singleton_prime X_ne_zero).mpr prime_X
  let S := Localization.AtPrime P
  let e := (aeval (R := Const) x).toRingHom
  have he : ∀ y : P.primeCompl, IsUnit (e y) := by
    intro y
    apply isUnit_iff_ne_zero.mpr
    intro h
    have hz : (y : Const[X]) = 0 := hinj (h.trans (map_zero e).symm)
    exact y.property (hz.symm ▸ P.zero_mem)
  let f : S →+* ℂ := IsLocalization.lift he
  obtain ⟨A, hA, hl⟩ := IsLocalRing.exists_factor_valuationRing f
  let g := f.codRestrict A.toSubring hA
  let i := algebraMap Const[X] S
  have hf (p : Const[X]) : (g (i p) : ℂ) = aeval x p := IsLocalization.lift_eq he p
  refine ⟨A, ?_, ?_⟩
  · intro y hy hn
    let a : Const := ⟨y,hy⟩
    have ha : a ≠ 0 := fun h => hn (congrArg Subtype.val h)
    have eq : (g (i (C a)) : ℂ) = y := by rw [hf, aeval_C]; rfl
    rw [← eq, ← A.valuation_eq_one_iff]
    exact (((isUnit_iff_ne_zero.mpr ha).map C).map i).map g
  · have eq : (g (i X) : ℂ) = x := by rw [hf, aeval_X]
    rw [← eq]
    apply lt_of_le_of_ne (A.valuation_le_one _)
    intro h
    have hunit := (A.valuation_eq_one_iff _).mpr h
    have h' := IsUnit.of_map g _ hunit
    exact (IsLocalization.AtPrime.isUnit_to_map_iff S P X).mp h' (Ideal.subset_span (by simp))

variable {v : Valuation ℂ Γ}
def Near (v : Valuation ℂ Γ) (x y : ℂ) : Prop := v (x-y) < 1

theorem Near.eqval {x y : ℂ} (h : Near v x y) (hy : v y = 1) : v x = 1 :=
  (v.map_eq_of_sub_lt (hy.symm ▸ h : v (x-y) < v y)).trans hy

theorem Near.add {x y a b : ℂ} (h : Near v x y) (g : Near v a b) :
    Near v (x+a) (y+b) := by
  unfold Near
  rw [show x+a-(y+b) = (x-y)+(a-b) by ring]
  exact v.map_add_lt h g

theorem Near.mul {x y a b : ℂ} (h : Near v x y) (g : Near v a b)
    (hx : v x = 1) (hb : v b = 1) : Near v (x*a) (y*b) := by
  unfold Near
  rw [show x*a-y*b = x*(a-b)+(x-y)*b by ring]
  apply v.map_add_lt <;> rw [map_mul]
  · rwa [hx,one_mul]
  · rwa [hb,mul_one]

theorem near_self (v : Valuation ℂ Γ) (x : ℂ) : Near v x x := by simp [Near]
theorem Near.pow {x y : ℂ} (h : Near v x y) (hx : v x = 1) (hy : v y = 1)
    (n : ℕ) : Near v (x^n) (y^n) := by
  induction n with
  | zero => simp [Near]
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact ih.mul h (by simp [hx]) hy

def geom (n : ℕ) (a b : ℂ) := ∑ i ∈ Finset.range n, a ^ i * b ^ (n-1-i)
theorem geom_unit (hv : Triv v) {a b : ℂ} (h : Near v a b) (hb : v b = 1)
    {n : ℕ} (hn : 0 < n) : v (geom n a b) = 1 := by
  have ha := h.eqval hb
  have e : Near v (geom n a b) (geom n b b) := by
    unfold Near geom
    rw [← Finset.sum_sub_distrib]
    apply v.map_sum_lt one_ne_zero
    intro i _
    exact (h.pow ha hb i).mul (near_self _ _) (by simp [ha]) (by simp [hb])
  apply e.eqval
  rw [geom,geom_sum₂_self,map_mul,map_pow,hb,one_pow,mul_one]
  exact hv (alg_nat _) (by exact_mod_cast hn.ne')

theorem close_pow {n : ℕ} (hn : 0 < n) {a b : ℂ} (h : v (a^n-b) < 1) :
    ∃ c : ℂ, c^n = b ∧ Near v a c := by
  let p : ℂ[X] := X^n - C b
  have e := eval_eq_prod_roots_sub_of_monic_of_splits_id
    (monic_X_pow_sub_C b hn.ne') (IsAlgClosed.splits p) a
  simp only [eval_sub,eval_pow,eval_X,eval_C] at e
  rw [e] at h
  have aux (l : Multiset ℂ) (hl : v (l.map (fun c => a-c)).prod < 1) :
      ∃ c ∈ l, Near v a c := by
    induction l using Multiset.induction_on with
    | empty => simp at hl
    | @cons c l ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul] at hl
      by_cases h1 : v (a-c) < 1
      · exact ⟨c, by simp, h1⟩
      have h2 : v (l.map (fun c => a-c)).prod < 1 := by
        by_contra! h3
        exact hl.not_ge (one_le_mul_of_one_le_of_one_le (le_of_not_gt h1) h3)
      obtain ⟨k,hk,hc⟩ := ih h2
      exact ⟨k,Multiset.mem_cons_of_mem hk,hc⟩
  obtain ⟨c,hc,hca⟩ := aux p.roots h
  have he := (mem_roots (X_pow_sub_C_ne_zero hn b)).mp hc
  exact ⟨c,by simpa [IsRoot, sub_eq_zero] using he,hca⟩

theorem unit_close (hv : Triv v) {n : ℕ} (hn : 0 < n) {a b : ℂ}
    (hb : Alg b) (hb1 : v b = 1) (h : v (a^n-b) < 1) :
    ∃ c : ℂ, Alg c ∧ v c = 1 ∧ v (a-c) = v (a^n-b) := by
  obtain ⟨c,hc,hac⟩ := close_pow hn h
  have ca := alg_iff.mpr (IsAlgebraic.of_pow hn (r := c) (by rw [hc]; exact alg_iff.mp hb))
  have cv := hv ca (by intro he; rw [he,zero_pow hn.ne'] at hc; simp [← hc] at hb1)
  refine ⟨c,ca,cv,?_⟩
  rw [← hc, ← geom_sum₂_mul, map_mul, show v (∑ i ∈ Finset.range n, a^i*c^(n-1-i)) = 1 from geom_unit hv hac cv hn,one_mul]

theorem near_geom {n : ℕ} {a b : ℂ} (h : Near v a b) (hb : v b = 1) :
    Near v (geom n a b) (n*b^(n-1)) := by
  have ha := h.eqval hb
  rw [← geom_sum₂_self]
  unfold Near geom
  rw [← Finset.sum_sub_distrib]
  apply v.map_sum_lt one_ne_zero
  intro i _
  exact (h.pow ha hb i).mul (near_self _ _) (by simp [ha]) (by simp [hb])

theorem near_pow_neg {a : ℂ} (h : Near v a (-1)) (m : ℕ) :
    Near v (a^m) ((-1)^m) :=
  h.pow (h.eqval (by simp)) (by simp) m

def Wave (m : ℕ) (s x σ u : ℂ) : Prop :=
  u ≠ 0 ∧ x*u = u^2 + 1 ∧ x*u*((u^2)^m+σ) = s*(σ*u^2+(u^2)^m)

theorem small_wave (hv : Triv v) {m : ℕ} (hm : 0 < m) {s x u : ℂ}
    (h : Wave m s x (-(-1)^m) u) (hx : v x < 1) (hu : v u = 1) :
    ∃ A B : ℂ, Near v A ((-1)^m*m) ∧ Near v B ((-1)^m*2) ∧ x^2*A = s*B := by
  obtain ⟨-,eq,rel⟩ := h
  let y := u^2
  let d : ℂ := (-1)^m
  have hy : Near v y (-1) := by
    unfold Near y
    rw [sub_neg_eq_add, ← eq, map_mul,hu,mul_one]; exact hx
  have vy : v y = 1 := by simp [y,hu]
  have vd : v (-d) = 1 := by simp [d]
  have hm1 : (m:ℂ) * (-1)^(m-1) = -(d*m) := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    simp [d,pow_succ]; ring
  refine ⟨y * geom m y (-1), -d*y+y^m,?_,?_,?_⟩
  · have hG := near_geom (n := m) hy (by simp)
    rw [hm1] at hG
    have H := hy.mul hG vy (hv ((alg_one.neg.pow m).mul (alg_nat m)).neg
      (by simp [d, hm.ne']))
    simpa using H
  · have H := ((near_self v (-d)).mul hy vd (by simp)).add (near_pow_neg hy m)
    convert H using 1
    change d*2 = -d * (-1) + d
    ring
  · change x * u * (y^m + -d) = s * (-d*y+y^m) at rel
    rw [← rel, ← sub_eq_add_neg]
    have eg : geom m y (-1) * (x*u) = y^m-d := by
      rw [eq, ← sub_neg_eq_add]; exact geom_sum₂_mul y (-1) m
    rw [← eg]
    unfold y
    ring

theorem small_u {u x : ℂ} (e : x*u = u^2+1) (hx : v x < 1) : v u = 1 := by
  have hlt : v (x*u) < 1 → v u = 1 := by
    intro h
    rw [e] at h
    have h1 := v.map_eq_of_sub_lt (x := -1) (y := u^2) (by simpa using h)
    rw [map_pow, v.map_neg, map_one] at h1
    rcases lt_trichotomy (v u) 1 with h|h|h
    · exact False.elim ((pow_lt_one₀ zero_le' h (by decide : 2 ≠ 0)).ne h1)
    · exact h
    · exact False.elim ((one_lt_pow₀ h (by decide : 2 ≠ 0)).ne' h1)
  by_cases hu : v u ≤ 1
  · exact hlt (by rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left zero_le' hx hu)
  have hu' := lt_of_not_ge hu
  have h2 := v.map_add_eq_of_lt_left (x := u^2) (y := 1)
    (by rw [map_one,map_pow]; exact one_lt_pow₀ hu' (by decide))
  rw [← e,map_mul,map_pow,pow_two] at h2
  exact False.elim ((mul_lt_mul_of_pos_right (hx.trans hu') (zero_lt_one.trans hu')).ne h2)

theorem wave_val (hv : Triv v) {m : ℕ} (hm : 0 < m) {s x u : ℂ}
    (h : Wave m s x (-(-1)^m) u) (hx : v x < 1) : v s = v x ^ 2 := by
  obtain ⟨A,B,hA,hB,e⟩ := small_wave hv hm h hx (small_u h.2.1 hx)
  have va := hA.eqval (hv ((alg_one.neg.pow m).mul (alg_nat m)) (by simp [hm.ne']))
  have vb := hB.eqval (hv ((alg_one.neg.pow m).mul alg_two) (by simp))
  have h' := congrArg v e
  rw [map_mul,map_pow,va,mul_one,map_mul,vb,mul_one] at h'
  exact h'.symm

theorem geom_bound {a b : ℂ} (ha : v a = 1) (hb : v b = 1) (m : ℕ) :
    v (geom m a b) ≤ 1 := by
  apply v.map_sum_le
  intro i _
  simp [ha,hb]

theorem geom_diff {y b c : ℂ} (hy : v y = 1) (hb : v b = 1) (hc : v c = 1)
    (m : ℕ) : v (geom m y b - geom m y c) ≤ v (b-c) := by
  unfold geom
  rw [← Finset.sum_sub_distrib]
  apply v.map_sum_le
  intro i _
  rw [← mul_sub, map_mul, map_pow, hy, one_pow, one_mul, ← geom_sum₂_mul, map_mul]
  exact mul_le_of_le_one_left' (geom_bound hb hc _)

def Sec (m : ℕ) (s d y : ℂ) : Prop := (y+1)*(y^m-d) = s*(y^m-d*y)

theorem sec_div {m : ℕ} {s d y b : ℂ} (hy : Sec m s d y) (hb : Sec m s d b)
    (hne : y ≠ b) : (y+1-s)*geom m y b + (b^m-d+s*d) = 0 := by
  apply (mul_eq_zero.mp (show ((y+1-s)*geom m y b + (b^m-d+s*d)) * (y-b) = 0 from ?_)).resolve_right
    (sub_ne_zero.mpr hne)
  rw [add_mul,mul_assoc,show geom m y b * (y-b) = _ from geom_sum₂_mul y b m]
  unfold Sec at *
  linear_combination hy - hb

theorem sec_unique (hv : Triv v) {m : ℕ} (hm : 0 < m) {s d y b c : ℂ}
    (hs : v s < 1) (hy : Sec m s d y) (hb : Sec m s d b) (hc : Sec m s d c)
    (ny : Near v y (-1)) (nb : Near v b (-1)) (nc : Near v c (-1))
    (hne : b ≠ c) : y=b ∨ y=c := by
  by_contra! h
  have f := sec_div hy hb h.1
  have g := sec_div hy hc h.2
  have vy := ny.eqval (by simp)
  have vb := nb.eqval (by simp)
  have vc := nc.eqval (by simp)
  have hbc : Near v b c := by
    unfold Near
    rw [show b-c = (b- -1) - (c- -1) by ring]
    exact v.map_sub_lt nb nc
  have e : (y+1-s)*(geom m y b - geom m y c) = -(b^m-c^m) := by
    linear_combination f - g
  have hvv := congrArg v e
  rw [map_mul,v.map_neg,← geom_sum₂_mul,map_mul,
    show v (∑ i ∈ Finset.range m, b^i*c^(m-1-i)) = 1 from geom_unit hv hbc vc hm,one_mul] at hvv
  have l : v (y+1-s) < 1 := v.map_sub_lt (by simpa [Near] using ny) hs
  exact (lt_of_le_of_lt (mul_le_mul_left' (geom_diff vy vb vc m) (v (y+1-s)))
    (mul_lt_of_lt_one_left (v.pos_iff.mpr (sub_ne_zero.mpr hne)) l)).ne hvv

theorem sec_inv {m : ℕ} {s d b : ℂ} (h : Sec m s d b) (hd : d^2 = 1) (hb : b ≠ 0) :
    Sec m s d b⁻¹ := by
  unfold Sec at *
  rw [inv_pow]
  apply mul_right_cancel₀ (mul_ne_zero hb (pow_ne_zero m hb))
  rw [show (b⁻¹+1)*((b^m)⁻¹-d)*(b*b^m) = (1+b)*(1-d*b^m) by
        rw [mul_mul_mul_comm,add_mul,inv_mul_cancel₀ hb,one_mul,sub_mul,inv_mul_cancel₀ (pow_ne_zero m hb)],
      show s*((b^m)⁻¹-d*b⁻¹)*(b*b^m) = s*(b-d*b^m) by
        rw [mul_assoc,sub_mul, 
            show (b^m)⁻¹ * (b*b^m) = b by rw [mul_comm b,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero m hb),one_mul],
            mul_assoc d,← mul_assoc b⁻¹,inv_mul_cancel₀ hb,one_mul]]
  linear_combination -d * h + (s*b - b - 1) * hd

theorem unique_wave (hv : Triv v) {m : ℕ} (hm : 0 < m) {s x u t w : ℂ}
    (ht : Wave m s t (-(-1)^m) w) (nt : t ≠ 0) (lt : v t < 1)
    (hx : Wave m s x (-(-1)^m) u) (lx : v x < 1) : x=t ∨ x= -t := by
  have hu := small_u hx.2.1 lx
  have hw := small_u ht.2.1 lt
  have hs : v s < 1 := by rw [wave_val hv hm ht lt]; exact pow_lt_one₀ zero_le' lt (by decide)
  have ny : Near v (u^2) (-1) := by
    unfold Near; rw [sub_neg_eq_add, ← hx.2.1,map_mul,hu,mul_one]; exact lx
  have nb : Near v (w^2) (-1) := by
    unfold Near; rw [sub_neg_eq_add, ← ht.2.1,map_mul,hw,mul_one]; exact lt
  have nc : Near v (w^2)⁻¹ (-1) := by
    unfold Near
    rw [sub_neg_eq_add,show (w^2)⁻¹ + 1 = (w^2+1)/(w^2) by have := ht.1; field_simp; ring,
      v.map_div,map_pow,hw,one_pow,div_one]
    simpa [Near] using nb
  have hne : w^2 ≠ (w^2)⁻¹ := by
    intro h
    have he : (w^2)^2 = 1 := by
      rw [pow_two]; exact (congrArg (fun a => w^2*a) h).trans (mul_inv_cancel₀ (pow_ne_zero 2 ht.1))
    rcases sq_eq_one_iff.mp he with h1|h1
    · have := hv alg_two (by norm_num)
      simp [Near,h1,one_add_one_eq_two,this] at nb
    · have e := ht.2.1
      rw [h1,neg_add_cancel] at e
      exact (mul_ne_zero nt ht.1) e
  have f : Sec m s ((-1)^m) (u^2) := by
    simpa only [Sec,hx.2.1,sub_eq_add_neg,neg_mul,add_comm] using hx.2.2
  have g : Sec m s ((-1)^m) (w^2) := by
    simpa only [Sec,ht.2.1,sub_eq_add_neg,neg_mul,add_comm] using ht.2.2
  have p := sec_unique hv hm hs f g (sec_inv g (by rw [←pow_mul,mul_comm,pow_mul];simp) (pow_ne_zero _ ht.1)) ny nb nc hne
  have sq (a z : ℂ) (hz : z ≠ 0) (e : a*z = z^2+1) : a^2 = z^2+2+(z^2)⁻¹ := by
    field_simp
    linear_combination (a*z+z^2+1)*e
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [sq x u hx.1 hx.2.1, sq t w ht.1 ht.2.1]
  rcases p with p|p
  · rw [p]
  · rw [p,inv_inv]; ring

theorem unit_or_inv {m : ℕ} {s x u σ : ℂ} (h : Wave m s x σ u) (hσ : σ^2=1) :
    Wave m s x σ u⁻¹ := by
  obtain ⟨n,e,f⟩ := h
  have e' : x*u⁻¹=(u⁻¹)^2+1 := by
    field_simp
    linear_combination u*e
  refine ⟨inv_ne_zero n,e',?_⟩
  have g : Sec m s (-σ) (u^2) := by
    simpa only [Sec,e,sub_neg_eq_add,neg_mul,neg_neg,sub_eq_add_neg,add_comm] using f
  have j := sec_inv g (by simpa using hσ) (pow_ne_zero 2 n)
  simpa only [Sec,e',inv_pow,sub_neg_eq_add,neg_mul,neg_neg,sub_eq_add_neg,add_comm] using j

theorem wave_unit {m : ℕ} (hm : 0 < m) {s x u σ : ℂ} (h : Wave m s x σ u)
    (hs : v s < 1) (vs : v σ = 1) (hu : v u ≤ 1) : v u = 1 := by
  by_contra hne
  have l := hu.lt_of_ne hne
  have ll := pow_lt_one₀ zero_le' l (by decide : 2 ≠ 0)
  have lll := pow_lt_one₀ zero_le' ll hm.ne'
  have h1 : v (u^2+1) = 1 := by rw [v.map_add_eq_of_lt_right (by simpa using ll),map_one]
  have h2 : v ((u^2)^m+σ) = 1 := by
    rw [v.map_add_eq_of_lt_right (by rw [map_pow,map_pow,vs]; exact lll),vs]
  have h3 : v (σ*u^2+(u^2)^m) ≤ 1 := by
    apply v.map_add_le
    · rw [map_mul,vs,one_mul,map_pow]; exact ll.le
    · rw [map_pow,map_pow]; exact lll.le
  have f := congrArg v h.2.2
  rw [h.2.1,map_mul,h1,h2,one_mul,map_mul] at f
  exact hs.not_ge (f.trans_le (mul_le_of_le_one_right' h3))

theorem large_close (hv : Triv v) {m : ℕ} (hm : 0 < m) {s x u σ : ℂ}
    (h : Wave m s x σ u) (hs : v s < 1) (asig : Alg σ) (vs : v σ = 1)
    (hu : v u = 1) (hx : 1 ≤ v x) :
    ∃ c : ℂ, Alg c ∧ v (x-c) ≤ v s := by
  have H : v (u^(2*m) - -σ) ≤ v s := by
    rw [sub_neg_eq_add,pow_mul]
    have F := congrArg v h.2.2
    rw [map_mul,map_mul,hu,mul_one,map_mul v s] at F
    apply le_trans (le_mul_of_one_le_left' hx)
    rw [F]
    apply mul_le_of_le_one_right'
    apply v.map_add_le <;> simp [vs,hu]
  obtain ⟨a,ha,va,hc⟩ := unit_close hv (Nat.mul_pos (by decide : 0<2) hm) asig.neg
    (by simp [vs]) (H.trans_lt hs)
  refine ⟨a+a⁻¹,ha.add ha.inv,?_⟩
  have hx' : x = u+u⁻¹ := by
    apply mul_right_cancel₀ h.1
    rw [h.2.1,add_mul,inv_mul_cancel₀ h.1,pow_two]
  have an : a ≠ 0 := v.ne_zero_iff.mp (by rw [va];exact one_ne_zero)
  have un := h.1
  rw [hx',add_sub_add_comm]
  apply v.map_add_le (hc.trans_le H)
  rw [show u⁻¹-a⁻¹ = (a-u)/(u*a) by field_simp, v.map_div,map_mul,va,hu,
      one_mul,div_one,v.map_sub_swap,hc]
  exact H

def Mode (m : ℕ) (s x σ : ℂ) : Prop :=
  (σ = (-1)^m ∨ σ = -(-1)^m) ∧ (∃ u, Wave m s x σ u) ∧
    (x = 0 → σ = (-1)^m) ∧ (x ≠ 0 → ¬ Alg x)

theorem other_close (hv : Triv v) {m : ℕ} (hm : 0 < m) {s x σ t w : ℂ}
    (ht : Wave m s t (-(-1)^m) w) (nt : t ≠ 0) (lt : v t < 1)
    (h : Mode m s x σ) (ne : ¬(σ = -(-1)^m ∧ (x=t ∨ x= -t))) :
    ∃ c : ℂ, Alg c ∧ v (x-c) < v t := by
  have hs := wave_val hv hm ht lt
  have ls : v s < v t := by rw [hs,pow_two]; exact mul_lt_of_lt_one_left (v.pos_iff.mpr nt) lt
  have vs : v σ = 1 := by rcases h.1 with e|e <;> simp [e]
  have sa : Alg σ := by rcases h.1 with e|e <;> rw [e]; exact alg_one.neg.pow _; exact (alg_one.neg.pow _).neg
  have ss : σ^2 = 1 := by
    rcases h.1 with e|e <;> rw [e] <;> (try rw [neg_sq])
    all_goals rw [←pow_mul,mul_comm,pow_mul]; simp
  obtain ⟨u,hu⟩ := h.2.1
  obtain ⟨z,hz,vz⟩ : ∃ z, Wave m s x σ z ∧ v z = 1 := by
    rcases v.val_le_one_or_val_inv_le_one u with l|l
    · exact ⟨u,hu,wave_unit hm hu (ls.trans lt) vs l⟩
    · exact ⟨u⁻¹,unit_or_inv hu ss,wave_unit hm (unit_or_inv hu ss) (ls.trans lt) vs l⟩
  rcases lt_or_ge (v x) 1 with lx | lx
  · rcases h.1 with e|e
    · subst σ
      refine ⟨0,alg_zero,?_⟩
      have H : Near v (z^2) (-1) := by
        unfold Near; rw [sub_neg_eq_add,←hz.2.1,map_mul,vz,mul_one];exact lx
      have g := (near_pow_neg H m).add (near_self _ ((-1)^m))
      have a := g.eqval (hv ((alg_one.neg.pow m).add (alg_one.neg.pow m))
        (by rw [←two_mul]; simp))
      have f := congrArg v hz.2.2
      rw [map_mul,map_mul,vz,mul_one,a,mul_one,map_mul] at f
      rw [sub_zero,f]
      apply lt_of_le_of_lt _ ls
      apply mul_le_of_le_one_right'
      apply v.map_add_le <;> simp [vz]
    · subst σ
      exact False.elim (ne ⟨rfl,unique_wave hv hm ht nt lt hz lx⟩)
  · obtain ⟨c,ha,hc⟩ := large_close hv hm hz (ls.trans lt) sa vs vz lx
    exact ⟨c,ha,hc.trans_lt ls⟩

variable {ι : Type} [Fintype ι]

theorem mode_ne {m : ℕ} {s x : ℂ} (h : Mode m s x (-(-1)^m)) : x ≠ 0 := by
  intro hz
  have e := h.2.2.1 hz
  have hne : (-1:ℂ)^m ≠ 0 := by simp
  apply hne
  linear_combination -e / 2

theorem fibre_sum (hv : Triv v) {m : ℕ} (hm : 0 < m) {s t w : ℂ}
    (ht : Wave m s t (-(-1)^m) w) (nt : t ≠ 0) (lt : v t < 1)
    (x σ : ι → ℂ) (h : ∀ i, Mode m s (x i) (σ i))
    (k : ι → ℤ) (hr : ∑ i, (k i : ℂ)*x i = 0)
    (z : ι → ℤ)
    (hz : ∀ i, (σ i = -(-1)^m ∧ (x i=t ∨ x i= -t)) → x i = (z i : ℂ) * t)
    (hn : ∀ i, ¬(σ i = -(-1)^m ∧ (x i=t ∨ x i= -t)) → z i = 0) :
    ∑ i, k i * z i = 0 := by
  have vp := v.pos_iff.mpr nt
  have ex : ∀ i, ∃ c : ℂ, Alg c ∧ v (x i - (z i:ℂ)*t - c) < v t := by
    intro i
    by_cases hc : σ i = -(-1)^m ∧ (x i=t ∨ x i= -t)
    · exact ⟨0,alg_zero,by simpa [hz i hc] using vp⟩
    · simpa [hn i hc] using other_close hv hm ht nt lt (h i) hc
  choose a ha hval using ex
  let N := ∑ i, k i * z i
  let b := ∑ i, (k i:ℂ)*a i
  have hb : Alg b := Const.sum_mem fun i _ => (alg_int _).mul (ha i)
  have small : v ((N:ℂ)*t + b) < v t := by
    have e : ∑ i, (k i:ℂ) * (x i - (z i:ℂ)*t - a i) = -((N:ℂ)*t+b) := by
      simp only [N,b,Int.cast_sum,Int.cast_mul,Finset.sum_mul,mul_sub,Finset.sum_sub_distrib,hr,
        mul_assoc]
      ring
    rw [←v.map_neg, ← e]
    apply v.map_sum_lt' vp
    intro i _
    by_cases h0 : (k i:ℂ)=0
    · simpa [h0] using vp
    rw [map_mul,hv (alg_int _) h0,one_mul]
    exact hval i
  by_contra hn0
  have h0 : (N:ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 from hn0)
  have h1 : v ((N:ℂ)*t) = v t := by rw [map_mul,hv (alg_int _) h0,one_mul]
  by_cases hb0 : b=0
  · rw [hb0,add_zero,h1] at small
    exact lt_irrefl _ small
  · have hb1 := hv hb hb0
    rw [v.map_add_eq_of_lt_right (h1.trans_lt (lt.trans_eq hb1.symm)),hb1] at small
    exact small.not_ge lt.le

end OddPath
end

/-! ## 3. Wave equation and transcendence from the endpoint recurrence -/
section
namespace OddPath

structure ChainData (m : ℕ) (s x σ : ℂ) (b : ℕ → ℂ) : Prop where
  pos : 0 < m
  sig : σ ^ 2 = 1
  nz : b 0 ≠ 0
  start : s*b 1 = x*b 0
  recu : ∀ i : ℕ, i+2 ≤ 2*m → b (i+2) = x*b (i+1)-b i
  flip : ∀ i : ℕ, i ≤ 2*m → b (2*m-i) = σ * b i

variable {m : ℕ} {s x σ : ℂ} {b : ℕ → ℂ}

theorem zero_sign (h : ChainData m s x σ b) (e : x = 0) : σ = (-1)^m := by
  have p (i : ℕ) (hi : i ≤ m) : b (2*i) = (-1)^i*b 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.mul_succ,h.recu _ (by omega),e,ih (by omega),pow_succ]; ring
  apply mul_right_cancel₀ h.nz
  exact (h.flip 0 (by omega)).symm.trans (p m le_rfl)

theorem backward (h : ChainData m s x σ b) (hx : Alg x) (u : ℂ)
    (i : ℕ) (hi : i < 2*m) (p : Alg (b i/u)) (q : Alg (b (i+1)/u)) :
    Alg (b 0/u) ∧ Alg (b 1/u) := by
  induction i with
  | zero => exact ⟨p,q⟩
  | succ i ih =>
    have e : b i/u = x * (b (i+1)/u) - b (i+2)/u := by
      rw [h.recu i (by omega)]; ring
    exact ih (by omega) (e.symm ▸ ((hx.mul p).sub q)) p

theorem transcend_mode (h : ChainData m s x σ b) (hs : ¬ Alg s) (hn : x ≠ 0) : ¬ Alg x := by
  intro hx
  apply hs
  have hm := h.pos
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have e : x*b (n+1) = (σ+1)*b n := by
    have a := h.flip n (by omega)
    rw [show 2*(n+1)-n = n+2 by omega, h.recu n (by omega)] at a
    linear_combination a
  have aσ : Alg σ := alg_iff.mpr (IsAlgebraic.of_pow (n := 2) (by decide)
    (by rw [h.sig]; exact alg_iff.mp alg_one))
  have ez : ∀ i, i < 2*(n+1) → b i = 0 → b (i+1) = 0 → False := by
    intro i
    induction i with
    | zero => exact fun _ hz _ => h.nz hz
    | succ i ih =>
      intro hi hz hz'
      rw [h.recu i (by omega),hz, mul_zero,zero_sub,neg_eq_zero] at hz'
      exact ih (by omega) hz' hz
  have bn : b n ≠ 0 := fun h0 => ez n (by omega) h0
    ((mul_eq_zero.mp (e.trans (by rw [h0,mul_zero]))).resolve_left hn)
  have ea : b (n+1)/b n = (σ+1)/x := by
    apply (div_eq_div_iff bn hn).mpr
    rw [mul_comm]; exact e
  obtain ⟨a,c⟩ := backward h hx (b n) n (by omega)
    (by rw [div_self bn]; exact alg_one)
    (by rw [ea]; exact (aσ.add alg_one).div hx)
  have hb : b 1 ≠ 0 := fun hz => (mul_ne_zero hn h.nz) (h.start.symm.trans (by rw [hz,mul_zero]))
  have eq : s = x * (b 0/b n) / (b 1/b n) := by
    apply (eq_div_iff (div_ne_zero hb bn)).mpr
    rw [←mul_div_assoc,h.start,mul_div_assoc]
  rw [eq]
  exact (hx.mul a).div c

theorem wave_mode (h : ChainData m s x σ b) :
    ∃ u, Wave m s x σ u := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (x^2-4) (by decide : 0<2)
  let u := (x+r)/2
  have e : x*u = u^2+1 := by unfold u; linear_combination -hr/4
  have ne : u ≠ 0 := by intro he; simp [he] at e
  refine ⟨u,ne,e,?_⟩
  have p (i : ℕ) (hi : i+1 ≤ 2*m) :
      u*b (i+1)-b i = u^i*(u*b 1-b 0) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [h.recu i hi,pow_succ',mul_assoc,←ih (by omega)]
      linear_combination b (i+1)*e
  have hm := h.pos
  have F := p (2*m-1) (by omega)
  rw [show 2*m-1+1 = 2*m-0 by omega,h.flip 0 (by omega),h.flip 1 (by omega)] at F
  have G := congrArg (fun z => u*s*z) F
  have pu : u*u^(2*m-1) = (u^2)^m := by
    rw [←pow_succ',Nat.sub_add_cancel (by omega),pow_mul]
  have Q : σ * (s*u^2-x*u)*b 0 = (u^2)^m * (u*x-s)*b 0 := by
    rw [←pu]
    dsimp at G
    linear_combination G + (u*σ+u*u^(2*m-1)*u)*h.start
  have H := mul_right_cancel₀ h.nz Q
  linear_combination -H

theorem mode_of_chain (h : ChainData m s x σ b) (hs : ¬ Alg s) : Mode m s x σ := by
  refine ⟨sq_eq_sq_iff_eq_or_eq_neg.mp ?_,wave_mode h,zero_sign h,transcend_mode h hs⟩
  rw [h.sig,←pow_mul,mul_comm,pow_mul]
  simp
end OddPath
end

/-! ## 4. Integer relations imply compatibility of the required signs -/
section
open Set
namespace OddPath

variable {ι : Type} [Fintype ι]
theorem hit_sign {m : ℕ} (hm : 0 < m) {s : ℂ}
    (a : ι → ℝ) (σ : ι → ℂ) (h : ∀ i, Mode m s (a i) (σ i))
    (b : Tor ι) (hb : ∀ i, (b i : ℂ) = (-1)^m * σ i) :
    b ∈ closure (range (flow a)) := by
  classical
  apply kronecker
  intro k hk
  have hr : ∑ i, (k i:ℂ)*(a i:ℂ) = 0 := by
    simpa [freq] using congrArg Complex.ofReal hk
  let d := (-1:ℂ)^m
  have dd : d*d=1 := by rw [←pow_two]; unfold d; rw [←pow_mul,mul_comm,pow_mul]; simp
  let g (i : ι) := if σ i = -d then (a i:ℂ)^2 else 0
  unfold chi
  rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image g)
    (g := g) (fun i hi => Finset.mem_image_of_mem g hi)]
  apply Finset.prod_eq_one
  intro r hr'
  by_cases r0 : r=0
  · apply Finset.prod_eq_one
    intro i hi
    have h0 := (Finset.mem_filter.mp hi).2.trans r0
    have hs : σ i = d := by
      rcases (h i).1 with e|e
      · exact e
      · have ne := mode_ne (e ▸ h i : Mode m s (a i) (-(-1)^m))
        simp [g, d,e,ne] at h0
    have one : b i = 1 := Circle.coe_injective (by rw [hb,hs]; exact dd)
    rw [one,one_zpow]
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hr'
  have sj : σ j = -d := by by_contra he; simp [g, he,Ne.symm r0] at hj
  rw [show g j = (a j:ℂ)^2 by simp [g,sj]] at hj
  let t := (a j:ℂ)
  have mt : Mode m s t (-(-1)^m) := sj ▸ h j
  have nt := mode_ne mt
  obtain ⟨A,hv,lt⟩ := place (mt.2.2.2 nt)
  obtain ⟨w,hw⟩ := mt.2.1
  have same (i : ι) : g i = r ↔ σ i = -d ∧ ((a i:ℂ)=t ∨ (a i:ℂ)= -t) := by
    unfold g
    split_ifs with e
    · rw [← hj, sq_eq_sq_iff_eq_or_eq_neg]
      simp [e,t]
    · simp [e,Ne.symm r0]
  let z (i : ι) : ℤ := if g i = r then (if (a i:ℂ)=t then 1 else -1) else 0
  have hz := fibre_sum hv hm hw nt lt (fun i => (a i:ℂ)) σ h k hr z
    (by
      intro i hi
      rw [show z i = _ from if_pos ((same i).mpr hi)]
      split_ifs with eq
      · simp [eq]
      · simp [hi.2.resolve_left eq])
    (fun i hi => if_neg (fun h0 => hi ( (same i).mp h0)))
  let c := Circle.exp Real.pi
  have hc : (c : ℂ) = -1 := Complex.exp_pi_mul_I
  have ci : c⁻¹ = c := Circle.coe_injective (by simp [hc])
  rw [Finset.prod_filter]
  have he (i : ι) :
      (if g i = r then b i ^ k i else (1:Circle)) = c^(k i*z i) := by
    by_cases hi : g i = r
    · have e : b i = c := Circle.coe_injective (by rw [hb,((same i).mp hi).1,mul_neg,dd,hc])
      rw [if_pos hi, e, mul_comm, zpow_mul]
      simp only [z, if_pos hi]
      split <;> simp [ci]
    · simp [z,hi]
  simp_rw [he]
  have aux (s' : Finset ι) :
      (∏ i ∈ s', c^(k i*z i)) = c^(∑ i ∈ s', k i*z i) := by
    induction s' using Finset.induction_on with
    | empty => simp
    | @insert i t h ih => rw [Finset.prod_insert h,Finset.sum_insert h, ih,zpow_add]
  rw [aux, hz, zpow_zero]
end OddPath
end

/-! ## 5. Weighted adjacency matrix and reflection of eigenvectors -/
section
open Matrix
namespace OddPath

abbrev Sites (m : ℕ) := Fin (2*m+1)

def weight {m : ℕ} (a : ℝ) (i : Sites m) : ℂ :=
  if i.val = 0 ∨ i.val = 2*m then (a : ℂ) else 1

/-- Symmetric zero-diagonal path on vertices 0,...,2m.
Each adjacent pair receives the product of its two vertex factors. -/
def path (m : ℕ) (a : ℝ) : Matrix (Sites m) (Sites m) ℂ :=
  Matrix.of fun i j =>
    if i.val+1 = j.val ∨ j.val+1 = i.val then weight a i * weight a j else 0

variable {m : ℕ} {a : ℝ} {x : ℂ}
theorem herm (m : ℕ) (a : ℝ) : (path m a).IsHermitian := by
  ext i j
  simp [path,weight,or_comm (a := j.val+1 = i.val)]
  split_ifs <;> simp

theorem weight_rev (i : Sites m) : weight a i.rev = weight a i := by
  unfold weight
  rw [Fin.val_rev]; split_ifs <;> first | rfl | omega

theorem path_rev (i j : Sites m) : path m a i.rev j.rev = path m a i j := by
  simp only [path,Matrix.of_apply,weight_rev,Fin.val_rev]
  split_ifs <;> first | rfl | omega

def seq (a : ℝ) (v : Sites m → ℂ) (k : ℕ) :=
  if hk : k < 2*m+1 then weight a (m := m) ⟨k,hk⟩ * v ⟨k,hk⟩ else 0

variable {v : Sites m → ℂ}

theorem initial (hm : 0 < m) (h : path m a *ᵥ v = x • v) :
    (a:ℂ)^2 * seq a v 1 = x * seq a v 0 := by
  let j : Sites m := ⟨1,by omega⟩
  have e : ∑ i, path m a 0 i * v i = x * v 0 := congrFun h 0
  rw [Finset.sum_eq_single j] at e
  · have ej : path m a 0 j = (a : ℂ) * weight a j := by simp [path,j,weight]
    rw [ej] at e
    have ez : seq a v 0 = (a:ℂ)*v 0 := by simp [seq,weight]
    have eo : seq a v 1 = weight a j*v j := dif_pos (by omega)
    rw [ez,eo]
    linear_combination (a:ℂ)*e
  · intro i _ hi
    have hn : i.val ≠ 1 := fun he => hi (Fin.ext he)
    simp [path,Ne.symm hn]
  · simp

theorem inside (h : path m a *ᵥ v = x • v) (k : ℕ) (hk : k+2 ≤ 2*m) :
    seq a v (k+2) = x * seq a v (k+1) - seq a v k := by
  let i : Sites m := ⟨k+1,by omega⟩
  let l : Sites m := ⟨k,by omega⟩
  let r : Sites m := ⟨k+2,by omega⟩
  have wi : weight a i = 1 := if_neg (by dsimp [i]; omega)
  have e : ∑ j, path m a i j * v j = x * v i := congrFun h i
  have eu (j : Sites m) : path m a i j * v j =
      (if j=l then weight a l * v l else 0) + (if j=r then weight a r * v r else 0) := by
    by_cases hj : j = l
    · subst j
      have lr : l ≠ r := by simp [l,r]
      simp [lr,path,i,l,weight,show k+1 ≠ 2*m by omega]
    by_cases hr : j = r
    · subst j
      simp [hj,path,i,r,weight,show k+1 ≠ 2*m by omega]
    have hn : ¬ (i.val+1=j.val ∨ j.val+1=i.val) := by
      intro he
      rcases he with he|he
      · exact hr (Fin.ext he.symm)
      · exact hj (Fin.ext (Nat.succ.inj he))
    simp [path,hj,hr,hn]
  simp_rw [eu] at e
  rw [Finset.sum_add_distrib] at e
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true] at e
  have eq : seq a v (k+1) = weight a i * v i := dif_pos (by omega)
  rw [eq,wi,one_mul, ← e, show seq a v k = weight a l * v l from dif_pos (by omega),
    show seq a v (k+2) = weight a r * v r from dif_pos (by omega), add_sub_cancel_left]

theorem from_left (hm : 0 < m) (ha : a ≠ 0) (h : path m a *ᵥ v = x • v)
    (h0 : v 0 = 0) : v = 0 := by
  have hz : seq a v 0 = 0 := by
    simp [seq, h0]
  have h1 := initial hm h
  rw [hz,mul_zero] at h1
  have ev (i : ℕ) (hi : i ≤ 2*m) : seq a v i = 0 := by
    induction i using Nat.twoStepInduction with
    | zero => exact hz
    | one => exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 (by exact_mod_cast ha))
    | more i h0 h1 => rw [inside h i hi, h0 (by omega), h1 (by omega),mul_zero,sub_zero]
  funext i
  have e := ev i.val (by omega)
  rw [seq,dif_pos i.isLt] at e
  exact (mul_eq_zero.mp e).resolve_left (by unfold weight; split <;> simp [ha])

theorem reflected (h : path m a *ᵥ v = x • v) :
    path m a *ᵥ (fun j => v j.rev) = x • (fun j => v j.rev) := by
  funext i
  have e : ∑ j, path m a i.rev j * v j = x*v i.rev := congrFun h i.rev
  rw [← Equiv.sum_comp Fin.revPerm] at e
  change ∑ j : Sites m, path m a i.rev j.rev * v j.rev = _ at e
  simp_rw [path_rev] at e
  exact e

theorem eigen_mode (hm : 0 < m) (ha : a ≠ 0) (hs : ¬ Alg ((a:ℂ)^2))
    (h : path m a *ᵥ v = x • v) (hn : v ≠ 0) :
    ∃ σ : ℂ, Mode m ((a:ℂ)^2) x σ ∧ ∀ i, v i.rev = σ * v i := by
  have nz : v 0 ≠ 0 := fun hz => hn (from_left hm ha h hz)
  let σ := v (Fin.last (2*m)) / v 0
  let w : Sites m → ℂ := fun i => v i.rev
  have hw : path m a *ᵥ (w - σ • v) = x • (w - σ • v) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, h, show path m a *ᵥ w = _ from reflected h,
      smul_sub,smul_comm σ x]
  have ew : w - σ • v = 0 := from_left hm ha hw (by
    change v (Fin.rev (0 : Sites m)) - σ * v 0 = 0
    rw [Fin.rev_zero,show σ * v 0 = _ from div_mul_cancel₀ _ nz,sub_self])
  have f (i : Sites m) : v i.rev = σ * v i := congrFun (sub_eq_zero.mp ew) i
  refine ⟨σ, mode_of_chain (b := seq a v) ?_ hs, f⟩
  refine ⟨hm,?_,?_,initial hm h,inside h,?_⟩
  · apply mul_right_cancel₀ nz
    rw [pow_two, mul_assoc, ← f, ← f, Fin.rev_rev,one_mul]
  · simp [seq,weight,ha,nz]
  · intro i hi
    let j : Sites m := ⟨i,by omega⟩
    have e : j.rev.val = 2*m-i := by rw [Fin.val_rev]; dsimp [j];omega
    rw [seq,seq,dif_pos (by omega),dif_pos (by omega)]
    rw [show (⟨2*m-i,by omega⟩ : Sites m) = j.rev from Fin.ext e.symm,weight_rev,f]
    change weight a j * (σ * v j) = σ * (weight a j * v j)
    ring

end OddPath
end

/-! ## 6. Spectral synthesis and strictly positive time -/
section
open Matrix Set
namespace OddPath
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def response (U : Matrix ι ι ℂ) (i j : ι) (z : Tor ι) : ℂ :=
  ∑ k, U i k * (z k : ℂ) * star U k j

omit [DecidableEq ι] in
theorem response_continuous (U : Matrix ι ι ℂ) (i j : ι) :
    Continuous (response U i j) := by
  unfold response
  apply continuous_finset_sum
  intro k _
  exact (continuous_const.mul (continuous_subtype_val.comp (continuous_apply k))).mul continuous_const

theorem response_exp {A : Matrix ι ι ℂ} (h : A.IsHermitian) (i j : ι) (t : ℝ) :
    NormedSpace.exp ℂ (((t : ℂ)*Complex.I) • A) i j =
      response h.eigenvectorUnitary i j (flow h.eigenvalues t) := by
  let U := h.eigenvectorUnitary
  let D : ι → ℂ := RCLike.ofReal ∘ h.eigenvalues
  let c := (t : ℂ)*Complex.I
  have H : c • A = (U : Matrix ι ι ℂ) * diagonal (c • D) * star (U : Matrix ι ι ℂ) := by
    rw [diagonal_smul,Matrix.mul_smul,Matrix.smul_mul]
    exact congrArg (fun a : Matrix ι ι ℂ => c • a) h.spectral_theorem
  change NormedSpace.exp ℂ (c • A) i j = _
  rw [H]
  have he : NormedSpace.exp ℂ ((U : Matrix ι ι ℂ) * diagonal (c • D) * star (U : Matrix ι ι ℂ)) =
      (U : Matrix ι ι ℂ) * NormedSpace.exp ℂ (diagonal (c • D)) * star (U : Matrix ι ι ℂ) :=
    Matrix.exp_units_conj ℂ (unitary.toUnits U) _
  rw [he,Matrix.exp_diagonal,Pi.exp_def,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_diagonal,← Complex.exp_eq_exp_ℂ]
  simp only [Pi.smul_apply,smul_eq_mul,D,Function.comp_apply,RCLike.ofReal_eq_complex_ofReal,
    flow,Circle.coe_exp,Complex.ofReal_mul,c,U]
  ring_nf

theorem positive_time {A : Matrix ι ι ℂ} (h : A.IsHermitian) (i j : ι) (hne : i ≠ j)
    {b : Tor ι} (hb : b ∈ closure (range (flow h.eigenvalues)))
    (hi : b⁻¹ = b)
    (hresp : ‖response h.eigenvectorUnitary i j b‖ = 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ 1-ε < ‖NormedSpace.exp ℂ ((-(t : ℂ)*Complex.I) • A) i j‖ := by
  let F := response h.eigenvectorUnitary i j
  have hF : Continuous F := response_continuous _ _ _
  let δ := min ε 1
  have hd : 0 < δ := lt_min hε zero_lt_one
  let W := {z : Tor ι | 1-δ < ‖F z‖ ∧ 1-δ < ‖F (z⁻¹)‖}
  have op : IsOpen W :=
    (isOpen_lt continuous_const hF.norm).inter
      (isOpen_lt continuous_const (hF.comp continuous_inv).norm)
  have hw : b ∈ W := by
    change 1-δ < ‖F b‖ ∧ 1-δ < ‖F (b⁻¹)‖
    rw [hi,show ‖F b‖ = 1 from hresp]
    constructor <;> linarith
  obtain ⟨_, hz, t, rfl⟩ := mem_closure_iff.mp hb W op hw
  have h0 := hz.1
  have h1 := hz.2
  have he : ∀ t : ℝ, F (flow h.eigenvalues t) =
      NormedSpace.exp ℂ (((t:ℂ)*Complex.I) • A) i j := fun t => (response_exp h i j t).symm
  have hδ : δ ≤ ε := min_le_left _ _
  rcases lt_trichotomy t 0 with ht|ht|ht
  · refine ⟨-t,neg_pos.mpr ht,?_⟩
    rw [Complex.ofReal_neg,neg_neg, ←he]
    exact lt_of_le_of_lt (by linarith : 1-ε ≤ 1-δ) h0
  · rw [ht,he,Complex.ofReal_zero,zero_mul,zero_smul,NormedSpace.exp_zero,
      Matrix.one_apply_ne hne, norm_zero] at h0
    exact False.elim (h0.not_ge (sub_nonneg.mpr (min_le_right _ _)))
  · have H : (flow h.eigenvalues t)⁻¹ = flow h.eigenvalues (-t) := by
      funext k; simp [flow,Circle.exp_neg]
    refine ⟨t,ht,?_⟩
    rw [H,he,Complex.ofReal_neg] at h1
    exact lt_of_le_of_lt (by linarith : 1-ε ≤ 1-δ) h1

/-- PGST from site zero to site 2m for the weighted path. -/
theorem odd_path_pgst (m : ℕ) (hm : 0 < m) (a : ℝ) (ha : Transcendental ℚ a)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ 1-ε <
      ‖NormedSpace.exp ℂ ((-(t : ℂ)*Complex.I) • path m a) (Fin.last (2*m)) 0‖ := by
  let H := herm m a
  let U : Matrix (Sites m) (Sites m) ℂ := H.eigenvectorUnitary
  have hat : Transcendental ℚ (a:ℂ) :=
    (transcendental_algebraMap_iff (S := ℝ) (A := ℂ) (algebraMap ℝ ℂ).injective).mpr ha
  have hs : ¬ Alg ((a:ℂ)^2) := fun e => hat (IsAlgebraic.of_pow (by decide : 0<2) (alg_iff.mp e))
  have na : a ≠ 0 := by intro e; apply hs; rw [e]; simpa using alg_zero
  have ex (j : Sites m) : ∃ σ : ℂ, Mode m ((a:ℂ)^2) (H.eigenvalues j) σ ∧
      ∀ i : Sites m, U i.rev j = σ * U i j := by
    let v : Sites m → ℂ := ⇑(H.eigenvectorBasis j)
    have hv : path m a *ᵥ v = (H.eigenvalues j:ℂ) • v := by
      rw [show path m a *ᵥ v = _ from H.mulVec_eigenvectorBasis j]
      funext i
      simp [v,Complex.real_smul]
    have ne : v ≠ 0 := by
      intro hz
      have e := H.star_eigenvectorUnitary_mulVec j
      change star U *ᵥ v = Pi.single j 1 at e
      rw [hz, Matrix.mulVec_zero] at e
      have bad := congrFun e j
      simp at bad
    obtain ⟨σ,hσ,hf⟩ := eigen_mode hm na hs hv ne
    refine ⟨σ,hσ,fun i => ?_⟩
    simp only [U,Matrix.IsHermitian.eigenvectorUnitary_apply]
    exact hf i
  choose σ hσ hf using ex
  let d := (-1:ℂ)^m
  have dd : d*d=1 := by rw [←pow_two]; unfold d; rw [←pow_mul,mul_comm,pow_mul]; simp
  have sq (i : Sites m) : σ i * σ i = 1 := by
    rcases (hσ i).1 with e|e
    · rw [e]; exact dd
    · rw [e,neg_mul_neg]; exact dd
  let b : Tor (Sites m) := fun i => ⟨d * σ i, by
    rcases (hσ i).1 with e|e
    · apply mem_sphere_zero_iff_norm.mpr
      rw [e,dd,norm_one]
    · apply mem_sphere_zero_iff_norm.mpr
      rw [e,mul_neg,dd,norm_neg,norm_one]⟩
  have hi : b⁻¹ = b := by
    funext i
    apply inv_eq_of_mul_eq_one_right
    apply Circle.coe_injective
    change (d*σ i)*(d*σ i) = 1
    rw [mul_mul_mul_comm,dd,sq,one_mul]
  have hp := hit_sign hm H.eigenvalues σ hσ b (fun _ => rfl)
  have hne : Fin.last (2*m) ≠ (0 : Sites m) := by
    intro he
    have G := congrArg Fin.val he
    simp only [Fin.val_last,Fin.val_zero] at G
    omega
  refine positive_time H _ _ hne hp hi ?_ ε hε
  have ev : response U (Fin.last (2*m)) 0 b = d := by
    have hu : (U * star U) 0 0 = 1 := by
      have eu : U * star U = 1 := unitary.mul_star_self_of_mem H.eigenvectorUnitary.property
      rw [eu]; simp
    calc
      _ = d * (U * star U) 0 0 := by
        rw [Matrix.mul_apply,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        have e := hf k 0
        rw [Fin.rev_zero] at e
        change U (Fin.last (2*m)) k * (d*σ k) * star U k 0 = _
        rw [e]
        linear_combination d * U 0 k * star U k 0 * (sq k)
      _ = d := by rw [hu,mul_one]
  change ‖response U (Fin.last (2*m)) 0 b‖ = 1
  rw [ev]
  simp [d]

end OddPath
end

namespace OddPath
open Matrix

/-- The same adjacency matrix written edge by edge. -/
def edges (m : ℕ) (a : ℝ) : Matrix (Fin (2*m+1)) (Fin (2*m+1)) ℂ :=
  Matrix.of fun i j =>
    if i.val + 1 = j.val then
      if i.val = 0 ∨ j.val = 2*m then (a : ℂ) else 1
    else if j.val + 1 = i.val then
      if j.val = 0 ∨ i.val = 2*m then (a : ℂ) else 1
    else 0

theorem path_eq_edges {m : ℕ} (hm : 0 < m) (a : ℝ) : path m a = edges m a := by
  ext i j
  simp only [path, edges, Matrix.of_apply, weight]
  split_ifs <;> first | rfl | omega | simp

/-- Explicit order n. Every odd n at least 3 is covered, with no hypothesis on
the spectrum, integer relations, field extensions, or approximation times. -/
theorem odd_order_pgst (n : ℕ) (hn : Odd n) (h3 : 3 ≤ n)
    (a : ℝ) (ha : Transcendental ℚ a) (ε : ℝ) (hε : 0 < ε) :
    let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j =>
      if i.val + 1 = j.val then
        if i.val = 0 ∨ j.val = n-1 then (a : ℂ) else 1
      else if j.val + 1 = i.val then
        if j.val = 0 ∨ i.val = n-1 then (a : ℂ) else 1
      else 0
    ∃ t : ℝ, 0 < t ∧ 1-ε <
      ‖NormedSpace.exp ℂ ((-(t : ℂ)*Complex.I) • A)
        ⟨n-1, by omega⟩ ⟨0, by omega⟩‖ := by
  obtain ⟨m,rfl⟩ := hn
  have hm : 0 < m := by omega
  have goal := odd_path_pgst m hm a ha ε hε
  rw [path_eq_edges hm a] at goal
  exact goal

end OddPath
#print OddPath.path
#print OddPath.weight
#check OddPath.odd_path_pgst
#print axioms OddPath.odd_path_pgst
#check OddPath.odd_order_pgst
#print axioms OddPath.odd_order_pgst

