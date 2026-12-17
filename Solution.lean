module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.LinearCombination
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.Polynomial.Content

/-!
# Common late prime factors in short divisor windows

This file proves the finite localization result used in Section 4 of
*Large prime factors of products of irreducible polynomial values*. The main theorem
is `DivisorWindows.polynomial_delta`. It is uniform in the reference block of a fixed
count vector. It uses a finite weighted law on distinct prime draws. The estimate
comes from comparing the sections obtained by resampling one coordinate.

The contribution concerns admissible divisors. The asymptotic bound on the greatest
prime factor and Erdős problem 976 are outside the scope of this file.
-/

@[expose] public section

open Finset Real
open scoped Classical
noncomputable section
namespace DivisorWindows

section Definitions

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ q, Fintype (Ω q)]

/-- The mass of a finite event, with no normalization built into the notation. -/
def mass {α : Type*} [Fintype α] (w : α → ℝ) (E : α → Prop) : ℝ :=
  ∑ x : α with E x, w x

/-- Labels are independent and may have distinct alphabets and laws. -/
def joint (p : ∀ q, Ω q → ℝ) (ω : ∀ q, Ω q) : ℝ :=
  ∏ q, p q (ω q)

def values (x : ∀ q, Ω q → ℝ) (ω : ∀ q, Ω q) (q : ι) : ℝ := x q (ω q)

/-- Factors with block index at most t. -/
def first (b : ι → ℕ) (t : ℕ) : Finset ι := univ.filter fun q ↦ b q ≤ t

/-- Labels in the m blocks immediately after the reference index i. -/
def band (b : ι → ℕ) (i m : ℕ) : Finset ι := first b (i + m) \ first b i

/-- Only the forward intervals of length strictly larger than K are needed. -/
def dense (b : ι → ℕ) (i K J : ℕ) (D : Finset ι) : Prop :=
  ∀ m ∈ Ico (K + 1) (J - i + 1), 99 * m ≤ 100 * (band b i m ∩ D).card

/-- Upper count condition on the labels, independent of their realized values. -/
def counts (b : ι → ℕ) (i K J : ℕ) : Prop :=
  ∀ m ∈ Ico (K + 1) (J - i + 1), 100 * (band b i m).card ≤ 101 * m

def omissions (S : Finset ι) (m : ℕ) : Finset (Finset ι) :=
  S.powerset.filter fun U ↦ 50 * U.card ≤ m

/-- Unit logarithmic window in a prescribed family of labelled divisors. -/
def window (A : Finset (Finset ι)) (x : ι → ℝ) (v : ℝ) : Finset (Finset ι) :=
  A.filter fun D ↦ (∑ q ∈ D, x q) ∈ Set.Ioc v (v + 1)

def weight (w : ι → ℝ) (D : Finset ι) : ℝ := ∏ q ∈ D, w q

/-- Agreement of all late factors, without choosing a window or weights. -/
def shared (b : ι → ℕ) (i K J : ℕ) (x : ι → ℝ) : Prop :=
  ∀ D E, dense b i K J D → dense b i K J E →
    |(∑ q ∈ D, x q) - ∑ q ∈ E, x q| ≤ 1 →
    D \ first b (i + K) = E \ first b (i + K)

/-- A single realization works for every admissible subfamily, all weights and all translates. -/
def localized (b : ι → ℕ) (i K J : ℕ) (x : ι → ℝ) : Prop :=
  shared b i K J x ∧
  ∀ A : Finset (Finset ι), (∀ D ∈ A, dense b i K J D) →
    ∀ w : ι → ℝ, (∀ q, w q ∈ Set.Icc (0 : ℝ) 1) →
    ∀ v : ℝ, ∃ u : ℝ, (∑ D ∈ window A x v, weight w D) ≤
      ∑ D ∈ window (first b (i + K)).powerset x u, weight w D

/-- Geometric tail corresponding to the per-distance saving in the proof. -/
def tailBound (K : ℕ) : ℝ :=
  exp (-(79 / 100 : ℝ) * ((K : ℝ) + 1)) / (1 - exp (-(79 / 100 : ℝ)))

end Definitions

section Divisors

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ q, Fintype (Ω q)]

variable {b : ι → ℕ} {i K J m : ℕ} {B C : ℝ} {p x : ∀ q, Ω q → ℝ}

section Arithmetic

omit [Fintype ι]

/-- For distinct primes the labels parametrize actual divisors bijectively. -/
theorem divisor_labels (f : ι → ℕ) (hi : Function.Injective f)
    (hp : ∀ q, (f q).Prime) (S : Finset ι) :
    Squarefree (∏ q ∈ S, f q) ∧
      ∀ d : ℕ, d ∣ (∏ q ∈ S, f q) ↔ ∃! A : Finset ι, A ⊆ S ∧ ∏ q ∈ A, f q = d :=
  have sq : Squarefree (∏ q ∈ S, f q) := squarefree_prod_of_pairwise_isCoprime
    (fun q _ r _ h ↦ Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (hp q) (hp r)).mpr (hi.ne h)))
    (fun q _ ↦ (hp q).squarefree)
  have prod : ∀ A : Finset ι, (∏ p ∈ A.image f, p) = ∏ q ∈ A, f q :=
    fun A ↦ prod_image (f := fun p : ℕ ↦ p) (hi.injOn (s := ↑A))
  have factor : ∀ A : Finset ι, (∏ q ∈ A, f q).primeFactors = A.image f :=
    fun A ↦ (congrArg Nat.primeFactors (prod A).symm).trans
      (Nat.primeFactors_prod (fun _ h ↦ (mem_image.mp h).elim fun q hq ↦ hq.2 ▸ hp q))
  ⟨sq, fun d ↦ ⟨fun hd ↦
    let A := S.filter fun q ↦ f q ∈ d.primeFactors
    have sub : d.primeFactors ⊆ S.image f :=
      (factor S) ▸ Nat.primeFactors_mono hd sq.ne_zero
    have eq : A.image f = d.primeFactors := Finset.ext fun p ↦
      ⟨fun h ↦ (mem_image.mp h).elim fun _ he ↦ he.2 ▸ (mem_filter.mp he.1).2,
       fun h ↦ (mem_image.mp (sub h)).elim fun q e ↦
         mem_image.mpr ⟨q, mem_filter.mpr ⟨e.1, e.2.symm ▸ h⟩, e.2⟩⟩
    have exactProd : ∏ q ∈ A, f q = d :=
      (prod A).symm.trans ((congrArg (fun U ↦ ∏ p ∈ U, p) eq).trans
        (Nat.prod_primeFactors_of_squarefree (sq.squarefree_of_dvd hd)))
    ⟨A, ⟨filter_subset _ _, exactProd⟩, fun B hB ↦
      have equal : B.image f = A.image f :=
        (factor B).symm.trans ((congrArg Nat.primeFactors hB.2).trans eq.symm)
      Finset.ext fun q ↦ by simpa [hi.eq_iff] using
        (show f q ∈ B.image f ↔ f q ∈ A.image f from by rw [equal])⟩,
    fun hd ↦ hd.exists.elim fun A hA ↦ hA.2 ▸ prod_dvd_prod_of_subset A S f hA.1⟩⟩

/-- The additive statistic in the windows is the logarithm of the integer product. -/
theorem log_product (f : ι → ℕ) (hp : ∀ q, (f q).Prime) (S : Finset ι) :
    log ((∏ q ∈ S, f q : ℕ) : ℝ) = ∑ q ∈ S, log (f q) :=
  (congrArg log (Nat.cast_prod f S)).trans
    (Real.log_prod fun q _ ↦ by exact_mod_cast (hp q).ne_zero)

end Arithmetic

def delta (A : Finset (Finset ι)) (x w : ι → ℝ) : ℝ :=
  ⨆ v : ℝ, ∑ D ∈ window A x v, weight w D

/-- The weighted multiplicity inequality follows for every subfamily obeying the forward
count condition, including the smaller admissible family in the paper. -/
theorem delta_le {y : ι → ℝ} (h : localized b i K J y)
    {A : Finset (Finset ι)} (hA : ∀ D ∈ A, dense b i K J D)
    {w : ι → ℝ} (hw : ∀ q, w q ∈ Set.Icc (0 : ℝ) 1) :
    delta A y w ≤ delta (first b (i + K)).powerset y w :=
  let S := (first b (i + K)).powerset
  have bound : BddAbove (Set.range fun v : ℝ ↦ ∑ D ∈ window S y v, weight w D) :=
    ⟨∑ D ∈ S, weight w D, fun _ h ↦ h.elim fun _ hv ↦
      hv ▸ sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ ↦ prod_nonneg fun q _ ↦ (hw q).1)⟩
  ciSup_le fun v ↦ (h.2 A hA w hw v).elim fun u hu ↦ hu.trans (le_ciSup bound u)

end Divisors

section Translation

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ q, Fintype (Ω q)]

variable {b : ι → ℕ} {i K J m : ℕ} {B C : ℝ} {p x : ∀ q, Ω q → ℝ}

omit [Fintype ι] in
/-- Delete a common late factor. The injection preserves the window after translating it
by exactly the logarithm of this factor. -/
private theorem translate (A : Finset (Finset ι)) (P : Finset ι) (x w : ι → ℝ)
    (hw : ∀ q, w q ∈ Set.Icc (0 : ℝ) 1) (v : ℝ)
    (h : ∀ D ∈ window A x v, ∀ E ∈ window A x v, D \ P = E \ P) :
    ∃ u : ℝ, (∑ D ∈ window A x v, weight w D) ≤ ∑ D ∈ window P.powerset x u, weight w D :=
  have nn : ∀ D, 0 ≤ weight w D := fun _ ↦ prod_nonneg fun q _ ↦ (hw q).1
  match (window A x v).eq_empty_or_nonempty with
  | .inl he =>
    ⟨v, (congrArg (fun S ↦ ∑ D ∈ S, weight w D) he).trans_le
      (sum_empty.trans_le (sum_nonneg fun D _ ↦ nn D))⟩
  | .inr ⟨E, he⟩ =>
    let u := v - ∑ q ∈ E \ P, x q
    let f := fun D : Finset ι ↦ D ∩ P
    have inj : Set.InjOn f ↑(window A x v) := fun D hd F hf eq ↦
      have same := h D hd F hf
      have ei : D ∩ P = F ∩ P := eq
      Finset.ext fun q ↦
        have ha : q ∈ D ∩ P ↔ q ∈ F ∩ P := ei ▸ Iff.rfl
        have hb : q ∈ D \ P ↔ q ∈ F \ P := same ▸ Iff.rfl
        by simp only [mem_inter, mem_sdiff] at ha hb; tauto
    have sub : (window A x v).image f ⊆ window P.powerset x u := fun D hd ↦
      (mem_image.mp hd).elim fun F hF ↦
        have hval : (∑ q ∈ F, x q) ∈ Set.Ioc v (v + 1) := (mem_filter.mp hF.1).2
        have heq : (∑ q ∈ F ∩ P, x q) + (∑ q ∈ E \ P, x q) = (∑ q ∈ F, x q) :=
          (congrArg ((∑ q ∈ F ∩ P, x q) + ·) (congrArg (fun S ↦ ∑ q ∈ S, x q)
            (h E he F hF.1))).trans (sum_inter_add_sum_sdiff _ _ _)
        hF.2 ▸ mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,
          show (∑ q ∈ F ∩ P, x q) ∈ Set.Ioc (v - ∑ q ∈ E \ P, x q)
            (v - (∑ q ∈ E \ P, x q) + 1) from
            ⟨by linarith [hval.1], by linarith [hval.2]⟩⟩
    ⟨u, sum_le_sum_of_injOn f inj sub
      (fun _ _ ↦ prod_le_prod_of_subset_of_le_one₀ inter_subset_left
        (fun q _ ↦ (hw q).1) (fun q _ _ ↦ (hw q).2)) (fun D _ _ ↦ nn D)⟩

theorem localized_of_shared {y : ι → ℝ} (h : shared b i K J y) : localized b i K J y :=
  ⟨h, fun A hA w hw v ↦ translate A _ y w hw v fun D hd E he ↦
    have hd' := (mem_filter.mp hd).2
    have he' := (mem_filter.mp he).2
    h D E (hA _ (mem_filter.mp hd).1) (hA _ (mem_filter.mp he).1)
      (abs_sub_le_iff.mpr
        ⟨by linarith [hd'.2, he'.1], by linarith [he'.2, hd'.1]⟩)⟩

end Translation

section Sampling

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ q, Fintype (Ω q)]

variable {b : ι → ℕ} {i K J m : ℕ} {B C : ℝ} {p x : ∀ q, Ω q → ℝ}
private theorem mass_cover {α β : Type*} [Fintype α] {w : α → ℝ} (hw : ∀ a, 0 ≤ w a)
    {E : α → Prop} (S : Finset β) (F : β → α → Prop)
    (h : ∀ a, E a → ∃ z ∈ S, F z a) :
    mass w E ≤ ∑ z ∈ S, mass w (F z) :=
  have pt : ∀ a, (if E a then w a else 0) ≤ ∑ z ∈ S, if F z a then w a else 0 :=
    fun a ↦
      let f := fun z ↦ if F z a then w a else 0
      have nn : ∀ z ∈ S, 0 ≤ f z := fun _ _ ↦ ite_nonneg (hw a) le_rfl
      if ha : E a then
        (h a ha).elim fun z hz ↦
          (ite_eq_left ha).trans_le ((ite_eq_left hz.2 : f z = w a).symm.trans_le
            (single_le_sum nn hz.1))
      else (ite_eq_right ha).trans_le (sum_nonneg nn)
  calc
    _ = ∑ a, if E a then w a else 0 := sum_filter _ _
    _ ≤ _ := sum_le_sum fun a _ ↦ pt a
    _ = ∑ z ∈ S, ∑ a, if F z a then w a else 0 := sum_comm
    _ = _ := sum_congr rfl fun _ _ ↦ (sum_filter _ _).symm

omit [∀ q, Fintype (Ω q)] in
private lemma joint_update (q : ι) (ω : ∀ q, Ω q) (a : Ω q) :
    joint p (Function.update ω q a) * p q (ω q) = joint p ω * p q a :=
  let g := fun (y : ∀ q, Ω q) k ↦ p k (y k)
  have eq : (∏ k ∈ univ.erase q, g (Function.update ω q a) k) =
      ∏ k ∈ univ.erase q, g ω k :=
    prod_congr rfl fun k hk ↦ congrArg (p k) (Function.update_of_ne (mem_erase.mp hk).1 _ _)
  calc
    _ = (g (Function.update ω q a) q *
          ∏ k ∈ univ.erase q, g (Function.update ω q a) k) * p q (ω q) :=
      congrArg (· * p q (ω q)) (mul_prod_erase univ _ (mem_univ q)).symm
    _ = (g ω q * ∏ k ∈ univ.erase q, g ω k) * p q a :=
      have u : g (Function.update ω q a) q = p q a := congrArg (p q) (Function.update_self _ _ _)
      by rw [u, eq, mul_right_comm, mul_comm (p q a), mul_right_comm _ (p q a)]
    _ = _ := congrArg (· * p q a) (mul_prod_erase univ _ (mem_univ q))

private lemma resample (q : ι) (E : (∀ q, Ω q) → Prop) :
    mass (joint p) E * (∑ a, p q a) =
      ∑ ω, joint p ω * mass (p q) (fun a ↦ E (Function.update ω q a)) :=
  let swap := fun z : (∀ q, Ω q) × Ω q ↦ (Function.update z.1 q z.2, z.1 q)
  have inv : Function.Involutive swap := fun _ ↦ by simp [swap]
  let g := fun z : (∀ q, Ω q) × Ω q ↦ if E z.1 then joint p z.1 * p q z.2 else 0
  calc
    _ = ∑ z, g z := by simp [Fintype.sum_prod_type, g, mass, sum_filter, sum_ite_irrel,
      ← Finset.mul_sum, Finset.sum_mul, ite_mul]
    _ = ∑ z, g (swap z) := (Equiv.sum_comp (inv.toPerm swap) g).symm
    _ = ∑ ω, joint p ω * mass (p q) (fun a ↦ E (Function.update ω q a)) :=
      by simp [Fintype.sum_prod_type, swap, g, mass, sum_filter, mul_sum, mul_ite, joint_update]

/-- A comparison on all sections survives multiplying by the other atom weights.
The event G may constrain all coordinates, for instance by forbidding repeated draws. -/
private theorem relative_bound (hp : ∀ q a, 0 ≤ p q a) (q : ι) (hq : 0 < ∑ a, p q a)
    (G E : (∀ q, Ω q) → Prop)
    (h : ∀ ω, mass (p q) (fun a ↦ G (Function.update ω q a) ∧ E (Function.update ω q a)) ≤
      C * mass (p q) (fun a ↦ G (Function.update ω q a))) :
    mass (joint p) (fun ω ↦ G ω ∧ E ω) ≤ C * mass (joint p) G :=
  (mul_le_mul_iff_left₀ hq).mp <| calc
    _ = ∑ ω, joint p ω * mass (p q)
        (fun a ↦ G (Function.update ω q a) ∧ E (Function.update ω q a)) :=
      resample q (fun ω ↦ G ω ∧ E ω)
    _ ≤ ∑ ω, joint p ω * (C * mass (p q) (fun a ↦ G (Function.update ω q a))) :=
      sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (h ω) (prod_nonneg fun k _ ↦ hp k _)
    _ = C * ∑ ω, joint p ω * mass (p q) (fun a ↦ G (Function.update ω q a)) :=
      (sum_congr rfl fun _ _ ↦ mul_left_comm _ C _).trans (mul_sum _ _ _).symm
    _ = _ := by rw [← resample q G, mul_assoc]

/-- Uniform bounds on every one-coordinate section give the same bound in the product.
The proof exchanges one independent sample with the coordinate in the full sample. -/
private theorem section_bound (hp : ∀ q a, 0 ≤ p q a) (hn : ∀ q, ∑ a, p q a = 1)
    (q : ι) (E : (∀ q, Ω q) → Prop)
    (h : ∀ ω, mass (p q) (fun a ↦ E (Function.update ω q a)) ≤ C) :
    mass (joint p) E ≤ C :=

  have total : (∑ ω, joint p ω) = 1 := (Fintype.prod_sum p).symm.trans
    (prod_eq_one fun k _ ↦ hn k)
  have hq : 0 < ∑ a, p q a := (hn q).symm ▸ zero_lt_one
  have step : ∀ ω, mass (p q) (fun a ↦ True ∧ E (Function.update ω q a)) ≤
      C * mass (p q) (fun _ ↦ True) := fun ω ↦ by simpa [mass, hn] using h ω
  by simpa [mass, total] using relative_bound hp q hq (fun _ ↦ True) E step

end Sampling

section LastDifference

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ q, Fintype (Ω q)]

variable {b : ι → ℕ} {i K J m : ℕ} {B C : ℝ} {p x : ∀ q, Ω q → ℝ}

/-- One pair of omitted subsets in the last differing block range. -/
def hit (b : ι → ℕ) (i m : ℕ) (B : ℝ) (U V : Finset ι) (y : ι → ℝ) : Prop :=
  (∃ q ∈ U, q ∉ V ∧ b q = i + m) ∧
    |(∑ q ∈ U, y q) - ∑ q ∈ V, y q| ≤ B + 1

def clash (b : ι → ℕ) (i m : ℕ) (B : ℝ) (y : ι → ℝ) : Prop :=
  ∃ z ∈ (omissions (band b i m) m) ×ˢ (omissions (band b i m) m),
    hit b i m B z.1 z.2 y

private lemma first_mem {q : ι} {t : ℕ} : q ∈ first b t ↔ b q ≤ t := by
  simp [first]

private lemma first_mono {t u : ℕ} (h : t ≤ u) : first b t ⊆ first b u :=
  fun _ hz ↦ first_mem.mpr ((first_mem.mp hz).trans h)

private lemma split_sum (D : Finset ι) (y : ι → ℝ) :
    (∑ q ∈ D, y q) + (∑ q ∈ band b i m \ D, y q) =
      (∑ q ∈ first b i ∩ D, y q) + (∑ q ∈ band b i m, y q) +
      (∑ q ∈ D \ first b (i + m), y q) :=
  have sub : first b i ∩ D ⊆ first b (i + m) ∩ D :=
    inter_subset_inter (first_mono (Nat.le_add_right _ _)) (Subset.refl _)
  have seteq : (first b (i + m) ∩ D) \ (first b i ∩ D) = band b i m ∩ D :=
    Finset.ext fun _ ↦ by simp only [band, mem_inter, mem_sdiff]; tauto
  have hs : (∑ q ∈ band b i m ∩ D, y q) + (∑ q ∈ first b i ∩ D, y q) =
      ∑ q ∈ first b (i + m) ∩ D, y q := seteq ▸ sum_sdiff (f := y) sub
  have hd := sum_inter_add_sum_sdiff D (first b (i + m)) y
  have hb := sum_inter_add_sum_sdiff (band b i m) D y
  by rw [inter_comm D] at hd; linarith only [hd, hb, hs]

private lemma omissions_close (D E : Finset ι) {y : ι → ℝ} (hy : ∀ q, 0 ≤ y q)
    (hB : (∑ q ∈ first b i, y q) ≤ B)
    (hd : |(∑ q ∈ D, y q) - ∑ q ∈ E, y q| ≤ 1)
    (ht : D \ first b (i + m) = E \ first b (i + m)) :
    |(∑ q ∈ band b i m \ D, y q) - ∑ q ∈ band b i m \ E, y q| ≤ B + 1 :=
  have bounds : ∀ S : Finset ι, (∑ q ∈ first b i ∩ S, y q) ∈ Set.Icc 0 B :=
    fun _ ↦ ⟨sum_nonneg fun q _ ↦ hy q,
      (sum_le_sum_of_subset_of_nonneg inter_subset_left (fun q _ _ ↦ hy q)).trans hB⟩
  have e := congrArg (fun S ↦ ∑ q ∈ S, y q) ht
  have d := split_sum (b := b) (i := i) (m := m) D y
  have f := split_sum (b := b) (i := i) (m := m) E y
  abs_sub_le_iff.mpr
    ⟨by linarith only [d, f, e, (bounds D).2, (bounds E).1, (abs_sub_le_iff.mp hd).2],
     by linarith only [d, f, e, (bounds D).1, (bounds E).2, (abs_sub_le_iff.mp hd).1]⟩

private lemma omit_mem (hc : counts b i K J) {D : Finset ι} (hd : dense b i K J D)
    (hm : m ∈ Ico (K + 1) (J - i + 1)) :
    band b i m \ D ∈ omissions (band b i m) m :=
  have s := card_sdiff_add_card_inter (band b i m) D
  have a := hc m hm
  have d := hd m hm
  mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset, by omega⟩

private lemma last_difference (hb : ∀ q, b q ≤ J) {D E : Finset ι}
    (h : D \ first b (i + K) ≠ E \ first b (i + K)) :
    ∃ m ∈ Ico (K + 1) (J - i + 1),
      D \ first b (i + m) = E \ first b (i + m) ∧
      ∃ q ∈ symmDiff D E, b q = i + m :=
  let S := symmDiff (D \ first b (i + K)) (E \ first b (i + K))
  have mem : ∀ q, q ∈ S ↔ q ∈ symmDiff D E ∧ i + K < b q :=
    fun _ ↦ by simp only [S, mem_symmDiff, mem_sdiff, first_mem, not_le]; tauto
  (S.exists_max_image b (symmDiff_nonempty.mpr h)).elim fun q hq ↦
    have e := (mem q).mp hq.1
    have lt := e.2
    have le := hb q
    let m := b q - i
    have hm : b q = i + m := by omega
    have same : D \ first b (i + m) = E \ first b (i + m) :=
      Classical.byContradiction fun ne ↦
        (symmDiff_nonempty.mpr ne).elim fun z hz ↦
          have e' : z ∈ symmDiff D E ∧ i + m < b z :=
            (show z ∈ symmDiff (D \ first b (i + m)) (E \ first b (i + m)) ↔
              z ∈ symmDiff D E ∧ i + m < b z from
              by simp only [mem_symmDiff, mem_sdiff, first_mem, not_le]; tauto).mp hz
          have lz := e'.2
          have hle := hq.2 z ((mem z).mpr ⟨e'.1, by omega⟩)
          by omega
    ⟨m, mem_Ico.mpr (by omega), same, q, e.1, hm⟩

private theorem bad_cover (hb : ∀ q, b q ≤ J) (hc : counts b i K J)
    {y : ι → ℝ} (hy : ∀ q, 0 ≤ y q) (hB : (∑ q ∈ first b i, y q) ≤ B)
    (hf : ¬ localized b i K J y) :
    ∃ m ∈ Ico (K + 1) (J - i + 1), clash b i m B y :=
  Classical.byContradiction fun hn ↦ hf <| localized_of_shared fun D E hd he hde ↦
    Classical.byContradiction fun ne ↦ hn <|
      (last_difference hb ne).elim fun m h ↦
        have hm := h.1
        have hu := omit_mem hc hd hm
        have hv := omit_mem hc he hm
        have eq := omissions_close D E hy hB hde h.2.1
        ⟨m, hm, h.2.2.elim fun q hq ↦
          have bq := hq.2
          have pos := (mem_Ico.mp hm).1
          have hmem : q ∈ band b i m := mem_sdiff.mpr
            ⟨first_mem.mpr bq.le, fun e ↦ (show i < b q from by omega).not_ge (first_mem.mp e)⟩
          (mem_symmDiff.mp hq.1).elim
            (fun hq ↦ ⟨(_, _), mem_product.mpr ⟨hv, hu⟩, ⟨q, mem_sdiff.mpr ⟨hmem, hq.2⟩,
              fun h ↦ (mem_sdiff.mp h).2 hq.1, bq⟩, (abs_sub_comm _ _).trans_le eq⟩)
            (fun hq ↦ ⟨(_, _), mem_product.mpr ⟨hu, hv⟩, ⟨q, mem_sdiff.mpr ⟨hmem, hq.2⟩,
              fun h ↦ (mem_sdiff.mp h).2 hq.1, bq⟩, eq⟩)⟩

end LastDifference

section Entropy

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ q, Fintype (Ω q)]

variable {b : ι → ℕ} {i K J m : ℕ} {B C : ℝ} {p x : ∀ q, Ω q → ℝ}

private lemma exp_neg_four : exp (-4) ≤ (1 : ℝ) / 50 :=
  have he : (2.7 : ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
  have h : (50 : ℝ) ≤ exp 4 :=
    calc
      _ ≤ (2.7 : ℝ) ^ 4 := by norm_num
      _ ≤ (exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he _
      _ = exp 4 := by simp
  (exp_neg 4).trans_le (by simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) h)

omit [Fintype ι] in
/-- Generating function estimate with no lower cutoff on m. -/
theorem omissions_bound (S : Finset ι) (hc : 100 * S.card ≤ 101 * m) :
    ((omissions S m).card : ℝ) ≤ exp ((105 / 1000 : ℝ) * m) :=
  let c : ℝ := (4 / 50 : ℝ) * m
  let f := fun _ : ι ↦ exp (-4)
  have nn : ∀ q, 0 ≤ f q := fun _ ↦ (exp_pos _).le
  have h : ∀ U ∈ omissions S m, 1 ≤ exp c * ∏ q ∈ U, f q :=
    fun U hu ↦
      have hs : 50 * (U.card : ℝ) ≤ m := by exact_mod_cast (mem_filter.mp hu).2
      calc
        _ ≤ exp (c + U.card * (-4)) := one_le_exp (by unfold c; linarith)
        _ = _ := by rw [exp_add, exp_nat_mul, show (∏ q ∈ U, f q) = exp (-4) ^ U.card from
          prod_const _]
  have cheb : (∑ q ∈ S, f q) ≤ (101 / 5000 : ℝ) * m :=
    have hc' : 100 * (S.card : ℝ) ≤ 101 * m := by exact_mod_cast hc
    calc
      _ ≤ ∑ _q ∈ S, (1 : ℝ) / 50 := sum_le_sum fun _ _ ↦ exp_neg_four
      _ = (S.card : ℝ) * (1 / 50) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by linarith
  calc
    _ = ∑ _U ∈ omissions S m, (1 : ℝ) := by simp
    _ ≤ ∑ U ∈ omissions S m, exp c * ∏ q ∈ U, f q := sum_le_sum h
    _ = exp c * ∑ U ∈ omissions S m, ∏ q ∈ U, f q := (mul_sum _ _ _).symm
    _ ≤ exp c * ∑ U ∈ S.powerset, ∏ q ∈ U, f q :=
      mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦
          prod_nonneg fun q _ ↦ nn q)) (exp_pos c).le
    _ = exp c * ∏ q ∈ S, (1 + f q) := congrArg (exp c * ·) (prod_one_add S).symm
    _ ≤ exp c * exp (∑ q ∈ S, f q) :=
      mul_le_mul_of_nonneg_left (prod_one_add_le_exp_sum S nn) (exp_pos _).le
    _ = exp (c + ∑ q ∈ S, f q) := (exp_add _ _).symm
    _ ≤ _ := exp_le_exp.mpr (by unfold c; linarith [Nat.cast_nonneg (α := ℝ) m])

private lemma geom_tail (K n : ℕ) :
    (∑ m ∈ Ico (K + 1) (n + 1), exp (-(79 / 100 : ℝ) * m)) ≤ tailBound K :=
  let r := exp (-(79 / 100 : ℝ))
  have h1 : r < 1 := exp_lt_one_iff.mpr (by norm_num)
  have hp : 0 < r := exp_pos _
  have eq : ∀ m : ℕ, exp (-(79 / 100 : ℝ) * m) = r ^ m := fun m ↦
    (congrArg exp (mul_comm _ _)).trans (exp_nat_mul _ _)
  have hh : exp (-(79 / 100 : ℝ) * ((K : ℝ) + 1)) = r ^ (K + 1) := by
    simpa using eq (K + 1)
  have upper : ∀ N : ℕ, (∑ t ∈ range N, r ^ t) ≤ 1 / (1 - r) := fun N ↦
    calc
      _ = (r ^ N - 1) / (r - 1) := geom_sum_eq h1.ne _
      _ = (1 - r ^ N) / (1 - r) := by rw [← neg_div_neg_eq, neg_sub, neg_sub]
      _ ≤ _ := div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hp.le _))
        (sub_nonneg.mpr h1.le)
  calc
    _ = ∑ m ∈ Ico (K + 1) (n + 1), r ^ m := sum_congr rfl fun m _ ↦ eq m
    _ = (r ^ (K + 1)) * ∑ t ∈ range (n + 1 - (K + 1)), r ^ t := by
      simp only [sum_Ico_eq_sum_range, pow_add, mul_sum]
    _ ≤ r ^ (K + 1) * (1 / (1 - r)) :=
      mul_le_mul_of_nonneg_left (upper _) (pow_nonneg hp.le _)
    _ = _ := by rw [tailBound, hh, ← mul_div_assoc, mul_one]

end Entropy

section Localization

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ q, Fintype (Ω q)]

variable {b : ι → ℕ} {i K J m : ℕ} {B C : ℝ} {p x : ∀ q, Ω q → ℝ}

omit [Fintype ι] [∀ q, Fintype (Ω q)] in
private lemma unchanged (ω : ∀ q, Ω q) (q : ι) (a : Ω q)
    {U : Finset ι} (h : q ∉ U) :
    (∑ k ∈ U, values x (Function.update ω q a) k) = ∑ k ∈ U, values x ω k :=
  sum_congr rfl fun k hk ↦
    congrArg (x k) (Function.update_of_ne (fun e : k = q ↦ h (e ▸ hk)) a ω)

/-- Each section of the event must fit in one interval. Its center can depend on
all the other coordinates. -/
def spread (v : (∀ q, Ω q) → ℝ) (x : ∀ q, Ω q → ℝ) (q : ι) (B c : ℝ) : Prop :=
  ∀ E : (∀ q, Ω q) → Prop, (∀ ω, ∃ t : ℝ, ∀ a, E (Function.update ω q a) →
    |x q a - t| ≤ B + 1) → mass v E ≤ c

variable {v : (∀ q, Ω q) → ℝ}

private lemma hit_bound (hC : 0 ≤ C) (U V : Finset ι)
    (hs : ∀ q, b q = i + m → spread v x q B (C * exp (-(m : ℝ)))) :
    mass v (fun ω ↦ hit b i m B U V (values x ω)) ≤ C * exp (-(m : ℝ)) :=
  if hv : ∃ q ∈ U, q ∉ V ∧ b q = i + m then
    hv.elim fun q hq ↦ hs q hq.2.2 _ fun ω ↦
      let t := (∑ k ∈ V, values x ω k) - ∑ k ∈ U.erase q, values x ω k
      have sub : ∀ a, hit b i m B U V (values x (Function.update ω q a)) →
          |x q a - t| ≤ B + 1 :=
        fun a ha ↦
          have same := unchanged (x := x) ω q a hq.2.1
          have rest := unchanged (x := x) ω q a (notMem_erase q U)
          have own : values x (Function.update ω q a) q = x q a :=
            congrArg (x q) (Function.update_self q _ _)
          have eq : x q a - t = (∑ k ∈ U, values x (Function.update ω q a) k) -
              ∑ k ∈ V, values x (Function.update ω q a) k :=
            by rw [← sum_erase_add U _ hq.1, rest, same, own]; unfold t; ring
          (congrArg abs eq).trans_le ha.2
      ⟨t, sub⟩
  else
    have h : ∀ ω, ¬ hit b i m B U V (values x ω) := fun _ e ↦ hv e.1
    have z : mass v (fun ω ↦ hit b i m B U V (values x ω)) = 0 := by simp [mass, h]
    z.trans_le (mul_nonneg hC (exp_pos _).le)

private theorem clash_bound (hv : ∀ ω, 0 ≤ v ω)
    (hc : 100 * (band b i m).card ≤ 101 * m) (hC : 0 ≤ C)
    (hs : ∀ q, b q = i + m → spread v x q B (C * exp (-(m : ℝ)))) :
    mass v (fun ω ↦ clash b i m B (values x ω)) ≤
      C * exp (-(79 / 100 : ℝ) * m) :=
  let S := omissions (band b i m) m
  let d := (105 / 1000 : ℝ) * m
  have hs' : (S.card : ℝ) ≤ exp d := omissions_bound _ hc
  have prod : ((S ×ˢ S).card : ℝ) ≤ exp d * exp d :=
    (show ((S ×ˢ S).card : ℝ) = (S.card : ℝ) * S.card from
      by rw [card_product, Nat.cast_mul]).trans_le
        (mul_le_mul hs' hs' (Nat.cast_nonneg _) (exp_pos _).le)
  calc
    _ ≤ ∑ z ∈ S ×ˢ S, mass v (fun ω ↦ hit b i m B z.1 z.2 (values x ω)) :=
      mass_cover (w := v) (E := fun ω ↦ clash b i m B (values x ω))
        hv (S ×ˢ S)
        (fun z ω ↦ hit b i m B z.1 z.2 (values x ω)) (fun _ h ↦ h)
    _ ≤ ∑ _z ∈ S ×ˢ S, C * exp (-(m : ℝ)) :=
      sum_le_sum fun _ _ ↦ hit_bound hC _ _ hs
    _ = ((S ×ˢ S).card : ℝ) * (C * exp (-(m : ℝ))) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (exp d * exp d) * (C * exp (-(m : ℝ))) :=
      mul_le_mul_of_nonneg_right prod (mul_nonneg hC (exp_pos _).le)
    _ = C * exp ((d + d) + -(m : ℝ)) := by rw [exp_add, exp_add]; ring
    _ = _ := congrArg (fun z ↦ C * exp z) (by unfold d; ring)

/-- Uniform finite localization from anti-concentration of single-coordinate sections. -/
private theorem localization_of_spread (hb : ∀ q, b q ≤ J) (hc : counts b i K J)
    (hv : ∀ ω, 0 ≤ v ω)
    (hx : ∀ q a, 0 ≤ x q a) (hB : ∀ ω, (∑ q ∈ first b i, values x ω q) ≤ B)
    (hC : 0 ≤ C)
    (hs : ∀ m ∈ Ico (K + 1) (J - i + 1), ∀ q, b q = i + m →
      spread v x q B (C * exp (-(m : ℝ)))) :
    mass v (fun ω ↦ ¬ localized b i K J (values x ω)) ≤ C * tailBound K :=
  calc
    _ ≤ ∑ m ∈ Ico (K + 1) (J - i + 1),
        mass v (fun ω ↦ clash b i m B (values x ω)) :=
      mass_cover hv _ (fun m ω ↦ clash b i m B (values x ω))
        (fun ω ↦ bad_cover hb hc (fun q ↦ hx q _) (hB ω))
    _ ≤ ∑ m ∈ Ico (K + 1) (J - i + 1), C * exp (-(79 / 100 : ℝ) * m) :=
      sum_le_sum fun m hm ↦ clash_bound hv (hc m hm) hC (hs m hm)
    _ ≤ _ := (mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left (geom_tail _ _) hC)

/-- Uniform finite localization for independent labelled logarithms. -/
theorem localization (hb : ∀ q, b q ≤ J) (hc : counts b i K J)
    (hp : ∀ q a, 0 ≤ p q a) (hn : ∀ q, ∑ a, p q a = 1)
    (hx : ∀ q a, 0 ≤ x q a) (hB : ∀ ω, (∑ q ∈ first b i, values x ω q) ≤ B)
    (hC : 0 ≤ C)
    (hs : ∀ m ∈ Ico (K + 1) (J - i + 1), ∀ q, b q = i + m → ∀ t : ℝ,
      mass (p q) (fun a ↦ |x q a - t| ≤ B + 1) ≤ C * exp (-(m : ℝ))) :
    mass (joint p) (fun ω ↦ ¬ localized b i K J (values x ω)) ≤ C * tailBound K :=
  localization_of_spread (v := joint p) hb hc (fun _ ↦ prod_nonneg fun q _ ↦ hp q _)
    hx hB hC fun m hm q hq E h ↦ section_bound hp hn q E fun ω ↦
      (h ω).elim fun t ht ↦
        (sum_le_sum_of_subset_of_nonneg
          (show (univ.filter fun a ↦ E (Function.update ω q a)) ⊆
            (univ.filter fun a ↦ |x q a - t| ≤ B + 1) from
              fun a ha ↦ mem_filter.mpr ⟨mem_univ _, ht a (mem_filter.mp ha).2⟩)
          (fun _ _ _ ↦ hp q _)).trans (hs m hm q hq t)

end Localization

section Concentration

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ q, Fintype (Ω q)]

section Prime

variable {α : Type*} [Fintype α] {P : α → ℕ} {u : α → ℝ} {j D B : ℝ}

private lemma unit_bin (hinj : Function.Injective P) (hprime : ∀ a, (P a).Prime)
    (hlo : ∀ a, exp (j - 1) ≤ log (P a)) (hu : ∀ a, 0 ≤ u a)
    (hD : 0 ≤ D) (hd : ∀ a, u a * P a ≤ D) (t : ℝ) :
    mass u (fun a ↦ log (P a) ∈ Set.Icc t (t + 1)) ≤ D * log 4 * exp (2 - j) :=
  let S := univ.filter fun a ↦ log (P a) ∈ Set.Icc t (t + 1)
  let F := D * exp (1 - j - t)
  have hF := mul_nonneg hD (exp_pos (1 - j - t)).le
  have hp : ∀ a, (0 : ℝ) < P a := fun a ↦ by exact_mod_cast (hprime a).pos
  have bound : ∀ a ∈ S, (exp t ≤ P a ∧ (P a : ℝ) ≤ exp (t + 1)) :=
    fun a ha ↦ ⟨(le_log_iff_exp_le (hp a)).mp (mem_filter.mp ha).2.1,
      (log_le_iff_le_exp (hp a)).mp (mem_filter.mp ha).2.2⟩
  have pt : ∀ a ∈ S, u a ≤ F * log (P a) := fun a ha ↦
    calc
      _ = (u a * exp t) * (exp (1 - j - t) * exp (j - 1)) :=
        by rw [mul_assoc, ← exp_add, ← exp_add, show t + (1 - j - t + (j - 1)) = 0 from by ring,
          exp_zero, mul_one]
      _ ≤ D * (exp (1 - j - t) * log (P a)) :=
        mul_le_mul ((mul_le_mul_of_nonneg_left (bound a ha).1 (hu a)).trans (hd a))
          (mul_le_mul_of_nonneg_left (hlo a) (exp_pos _).le)
          (mul_nonneg (exp_pos _).le (exp_pos _).le) hD
      _ = _ := (mul_assoc _ _ _).symm
  have th : (∑ a ∈ S, log (P a)) ≤ Chebyshev.theta (exp (t + 1)) :=
    have sub : S.image P ⊆ Nat.primesLE ⌊exp (t + 1)⌋₊ :=
      fun _ ha ↦ (mem_image.mp ha).elim fun a e ↦ e.2 ▸ Nat.mem_primesLE.mpr
        ⟨(Nat.le_floor_iff (exp_pos _).le).mpr (bound a e.1).2, hprime a⟩
    (sum_le_sum_of_injOn (g := fun k : ℕ ↦ log k) P hinj.injOn sub
      (fun _ _ ↦ le_rfl) (fun _ hk _ ↦ log_nonneg (by exact_mod_cast
        (Nat.mem_primesLE.mp hk).2.one_le))).trans_eq (Chebyshev.theta_eq_sum_primesLE _).symm
  calc
    _ = ∑ a ∈ S, u a := by simp [mass, S]
    _ ≤ ∑ a ∈ S, F * log (P a) := sum_le_sum pt
    _ = F * ∑ a ∈ S, log (P a) := (mul_sum _ _ _).symm
    _ ≤ F * (log 4 * exp (t + 1)) := mul_le_mul_of_nonneg_left
      (th.trans (Chebyshev.theta_le_log4_mul_x (exp_pos _).le)) hF
    _ = D * log 4 * (exp (1 - j - t) * exp (t + 1)) := by unfold F; ring
    _ = _ := by rw [← exp_add, show 1 - j - t + (t + 1) = 2 - j from by ring]

/-- A prime logarithm concentration estimate from Chebyshev's theta bound alone. -/
theorem prime_concentration (hinj : Function.Injective P) (hprime : ∀ a, (P a).Prime)
    (hlo : ∀ a, exp (j - 1) ≤ log (P a)) (hu : ∀ a, 0 ≤ u a)
    (hD : 0 ≤ D) (hd : ∀ a, u a * P a ≤ D) (hB : 0 ≤ B) (t : ℝ) :
    mass u (fun a ↦ |log (P a) - t| ≤ B + 1) ≤
      (2 * B + 3) * (D * log 4 * exp (2 - j)) :=
  let N := ⌊2 * (B + 1)⌋₊ + 1
  let l := t - (B + 1)
  let F := fun (k : ℕ) a ↦ log (P a) ∈ Set.Icc (l + k) (l + k + 1)
  have cov : ∀ a, |log (P a) - t| ≤ B + 1 → ∃ k ∈ range N, F k a :=
    fun a ha ↦
      let v := log (P a) - l
      have lo : 0 ≤ v := by unfold v l; linarith [(abs_le.mp ha).1]
      have hi : v ≤ 2 * (B + 1) := by unfold v l; linarith [(abs_le.mp ha).2]
      ⟨⌊v⌋₊, mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hi)),
        ⟨by unfold v; linarith [Nat.floor_le lo],
         by unfold v; linarith [Nat.lt_floor_add_one v]⟩⟩
  have hN : (N : ℝ) ≤ 2 * B + 3 := by
    simpa only [N, Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_assoc,
      show (2 : ℝ) + 1 = 3 from by norm_num] using
      add_le_add_left (Nat.floor_le (show (0 : ℝ) ≤ 2 * (B + 1) from by linarith)) 1
  calc
    _ ≤ ∑ k ∈ range N, mass u (F k) := mass_cover hu _ _ cov
    _ ≤ ∑ _k ∈ range N, D * log 4 * exp (2 - j) :=
      sum_le_sum fun k _ ↦ unit_bin hinj hprime hlo hu hD hd (l + k)
    _ = (N : ℝ) * (D * log 4 * exp (2 - j)) := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hN
      (mul_nonneg (mul_nonneg hD (log_nonneg (by norm_num))) (exp_pos _).le)

end Prime

end Concentration

section PrimeDraws

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ q, Fintype (Ω q)]

variable {b : ι → ℕ} {i K J m : ℕ} {B C : ℝ} {p x : ∀ q, Ω q → ℝ}

variable {P : ∀ q, Ω q → ℕ} {H : ℕ} {D R : ℝ}

/-- Only the first i blocks enter this cap. -/
def cap (b : ι → ℕ) (i H : ℕ) : Prop :=
  ∀ j ≤ i, (univ.filter fun q ↦ b q = j).card ≤ H

/-- Label alphabets consist of primes in the prescribed logarithmic blocks. -/
def primeBlocks (b : ι → ℕ) (P : ∀ q, Ω q → ℕ) : Prop :=
  (∀ q, Function.Injective (P q)) ∧ (∀ q a, (P q a).Prime) ∧
  ∀ q a, log (P q a) ∈ Set.Ioc (exp (b q - 1 : ℝ)) (exp (b q))

def logs (P : ∀ q, Ω q → ℕ) (q : ι) (a : Ω q) : ℝ := log (P q a)

def primeConstant (H : ℕ) (D : ℝ) : ℝ :=
  (4 * H + 3) * (D * log 4 * exp 2)

def width (i H : ℕ) : ℝ := 2 * H * exp i

def distinct (P : ∀ q, Ω q → ℕ) (ω : ∀ q, Ω q) : Prop :=
  Function.Injective fun q ↦ P q (ω q)

private lemma block_sum {y : ι → ℝ} (hy : ∀ q, y q ≤ exp (b q))
    (hq : (univ.filter fun q ↦ b q = i).card ≤ H) :
    (∑ q : ι with b q = i, y q) ≤ H * exp i :=
  calc
    _ ≤ ∑ _q : ι with b _q = i, exp i :=
      sum_le_sum fun q hq ↦ (hy q).trans_eq (congrArg (fun t : ℕ ↦ exp t) (mem_filter.mp hq).2)
    _ = ((univ.filter fun q ↦ b q = i).card : ℝ) * exp i := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq) (exp_pos _).le

private lemma prefix_bound {i : ℕ} {y : ι → ℝ} (hy : ∀ q, y q ≤ exp (b q))
    (hq : cap b i H) : (∑ q ∈ first b i, y q) ≤ width i H :=
  match i with
  | 0 =>
    have z := block_sum hy (hq 0 le_rfl)
    have nn : 0 ≤ (H : ℝ) * exp (0 : ℕ) := mul_nonneg (Nat.cast_nonneg _) (exp_pos _).le
    have e : first b 0 = (univ.filter fun q ↦ b q = 0) := by simp [first]
    by rw [e, width]; linarith
  | n + 1 =>
    let S := univ.filter fun q ↦ b q = n + 1
    have su : first b n ⊆ first b (n + 1) := fun q h ↦
      mem_filter.mpr ⟨mem_univ q, Nat.le_succ_of_le (mem_filter.mp h).2⟩
    have diff : first b (n + 1) \ first b n = S := Finset.ext fun _ ↦
      by simp only [first, mem_sdiff, S, mem_filter, mem_univ, true_and]; omega
    have id : (∑ q ∈ S, y q) + (∑ q ∈ first b n, y q) = ∑ q ∈ first b (n + 1), y q :=
      diff ▸ sum_sdiff (f := y) su
    have tail := block_sum hy (hq (n + 1) le_rfl)
    have ih := prefix_bound hy (i := n) (fun j hj ↦ hq j (Nat.le_succ_of_le hj))
    have ratio : 2 * exp n ≤ exp ((n + 1 : ℕ) : ℝ) :=
      (mul_le_mul_of_nonneg_right exp_one_gt_two.le (exp_pos n).le).trans_eq
        (by rw [← exp_add, Nat.cast_add, Nat.cast_one, add_comm])
    have delta : width n H ≤ H * exp ((n + 1 : ℕ) : ℝ) :=
      (show width n H = H * (2 * exp n) from by unfold width; ring).trans_le
        (mul_le_mul_of_nonneg_left ratio (Nat.cast_nonneg _))
    by rw [← id, width]; linarith only [tail, ih, delta]
termination_by i

private lemma prim_nn (hD : 0 ≤ D) : 0 ≤ primeConstant H D :=
  mul_nonneg (by positivity) (mul_nonneg (mul_nonneg hD (log_nonneg (by norm_num))) (exp_pos _).le)

omit [Fintype ι] in
private lemma prime_small (hP : primeBlocks b P)
    (hp : ∀ q a, 0 ≤ p q a) (hD : 0 ≤ D) {q : ι}
    (hd : ∀ a, p q a * P q a ≤ D) (hq : b q = i + m) (t : ℝ) :
    mass (p q) (fun a ↦ |logs P q a - t| ≤ width i H + 1) ≤
      primeConstant H D * exp (-(m : ℝ)) :=
  have hsize : 2 * width i H + 3 ≤ (4 * H + 3) * exp i :=
    by unfold width; linarith [Real.one_le_exp (Nat.cast_nonneg i)]
  have nn := mul_nonneg (mul_nonneg hD (log_nonneg (show (1 : ℝ) ≤ 4 from by norm_num)))
    (exp_pos (2 - (b q : ℝ))).le
  calc
    _ ≤ _ := prime_concentration (hP.1 q) (hP.2.1 q) (fun a ↦ (hP.2.2 q a).1.le)
      (hp q) hD hd (show 0 ≤ width i H from by unfold width; positivity) t
    _ ≤ _ := mul_le_mul_of_nonneg_right hsize nn
    _ = (4 * H + 3) * (D * log 4 * (exp i * exp (2 - (b q : ℝ)))) := by ring
    _ = (4 * H + 3) * (D * log 4 * (exp 2 * exp (-(m : ℝ)))) :=
      by rw [← exp_add, ← exp_add, hq, Nat.cast_add, show
        (i : ℝ) + (2 - (i + (m : ℝ))) = 2 + -(m : ℝ) from by ring]
    _ = _ := by unfold primeConstant; ring

/-- No estimate of the concentration of prime draws is assumed. -/
theorem prime_localization (hb : ∀ q, b q ≤ J) (hc : counts b i K J) (hH : cap b i H)
    (hP : primeBlocks b P) (hp : ∀ q a, 0 ≤ p q a) (hn : ∀ q, ∑ a, p q a = 1)
    (hD : 0 ≤ D) (hd : ∀ q, i + K < b q → ∀ a, p q a * P q a ≤ D) :
    mass (joint p) (fun ω ↦ ¬ localized b i K J (values (logs P) ω)) ≤
      primeConstant H D * tailBound K :=
  localization hb hc hp hn
    (fun q a ↦ (exp_pos _).le.trans (hP.2.2 q a).1.le)
    (B := width i H) (fun ω ↦ prefix_bound (fun q ↦ (hP.2.2 q (ω q)).2) hH)
    (prim_nn hD) fun _ hm q hq ↦
      prime_small hP hp hD (hd q (by have := (mem_Ico.mp hm).1; omega)) hq

end PrimeDraws

section DistinctDraws

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ q, Fintype (Ω q)]

variable {b : ι → ℕ} {i K J m : ℕ} {B C : ℝ} {p x : ∀ q, Ω q → ℝ}

variable {P : ∀ q, Ω q → ℕ} {H : ℕ} {D R : ℝ}

private lemma tail_ge (K : ℕ) :
    exp (-(79 / 100 : ℝ) * ((K : ℝ) + 1)) ≤ tailBound K :=
  have h1 : exp (-(79 / 100 : ℝ)) < 1 := exp_lt_one_iff.mpr (by norm_num)
  (le_div_iff₀ (sub_pos.mpr h1)).mpr
    (mul_le_of_le_one_right (exp_pos _).le (sub_le_self _ (exp_pos _).le))

private lemma tail_pos (K : ℕ) : 0 < tailBound K := (exp_pos _).trans_le (tail_ge K)

omit [Fintype ι] [∀ q, Fintype (Ω q)] in
private lemma block_le (hP : primeBlocks b P) {q r : ι} {a : Ω q} {v : Ω r}
    (h : P q a = P r v) : b q ≤ b r :=
  le_of_not_gt fun lt ↦
    have l : (b r : ℝ) + 1 ≤ b q := by exact_mod_cast lt
    have h1 := (hP.2.2 q a).1
    have h2 := (hP.2.2 r v).2
    have e : log (P q a) = log (P r v) := by rw [h]
    (exp_le_exp.mpr (show (b r : ℝ) ≤ b q - 1 from by linarith)).not_gt
      (h1.trans_le (e.trans_le h2))

/-- In a nonempty section of the distinctness condition a forbidden prime must
occur at another label of the same block. -/
private lemma forbidden_count (hP : primeBlocks b P) {q : ι} (hq : b q = i + m)
    (hm : 0 < m) (ω : ∀ q, Ω q) (a₀ : Ω q) (h₀ : distinct P (Function.update ω q a₀)) :
    (univ.filter fun a ↦ ¬ distinct P (Function.update ω q a)).card ≤ (band b i m).card :=
  let Z := univ.filter fun a ↦ ¬ distinct P (Function.update ω q a)
  let f := fun r ↦ P r (ω r)
  have sub : Z.image (P q) ⊆ (band b i m).image f := fun n hn ↦
    (mem_image.mp hn).elim fun a ha ↦
      have bad := (mem_filter.mp ha.1).2
      have other : ∃ r, r ≠ q ∧ P q a = f r :=
        Classical.byContradiction fun h ↦ bad <| fun r s e ↦
          have avoid : ∀ k, k ≠ q → P q a ≠ f k := fun k hk eq ↦ h ⟨k, hk, eq⟩
          if hr : r = q then
            if hs : s = q then hr.trans hs.symm
            else False.elim <| avoid s hs (by subst r; simpa [Function.update_of_ne hs, f] using e)
          else if hs : s = q then
            False.elim <| avoid r hr (by subst s; simpa [Function.update_of_ne hr, f] using e.symm)
          else h₀ (by simpa [Function.update_of_ne hr, Function.update_of_ne hs] using e)
      other.elim fun r h ↦
        have eq := le_antisymm (block_le hP h.2) (block_le hP h.2.symm)
        have mem : r ∈ band b i m := by simp [band, first, ← eq, hq, hm.ne']
        mem_image.mpr ⟨r, mem, h.2.symm.trans ha.2⟩
  (card_image_of_injective Z (hP.1 q)).symm.trans_le ((card_le_card sub).trans card_image_le)

private lemma decay (hm : K + 1 ≤ m) :
    2 * (m : ℝ) * exp (-(m : ℝ)) ≤ 10 * tailBound K :=
  have he : 2 * (m : ℝ) ≤ 10 * exp ((21 / 100 : ℝ) * m) :=
    by linarith [add_one_le_exp ((21 / 100 : ℝ) * m), Nat.cast_nonneg (α := ℝ) m]
  have hk : (K : ℝ) + 1 ≤ m := by exact_mod_cast hm
  calc
    _ ≤ 10 * exp ((21 / 100 : ℝ) * m) * exp (-(m : ℝ)) :=
      mul_le_mul_of_nonneg_right he (exp_pos _).le
    _ = 10 * exp (-(79 / 100 : ℝ) * m) := by
      rw [mul_assoc, ← exp_add, show 21 / 100 * (m : ℝ) + -m = -(79 / 100 : ℝ) * m from by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((exp_le_exp.mpr (by linarith)).trans (tail_ge K)) (by norm_num)

private lemma forbidden_weight (hP : primeBlocks b P) (hc : counts b i K J)
    (hp : ∀ q a, 0 ≤ p q a) (hD : 0 ≤ D)
    {q : ι} (hq : b q = i + m) (hm : m ∈ Ico (K + 1) (J - i + 1))
    (hd : ∀ a, p q a * P q a ≤ D)
    (ω : ∀ q, Ω q) (a₀ : Ω q) (h₀ : distinct P (Function.update ω q a₀)) :
    mass (p q) (fun a ↦ ¬ distinct P (Function.update ω q a)) ≤ 10 * D * tailBound K :=
  let Z := univ.filter fun a ↦ ¬ distinct P (Function.update ω q a)
  have hcard : (Z.card : ℝ) ≤ 2 * m :=
    have le := (mem_Ico.mp hm).1
    have c : Z.card ≤ (band b i m).card := forbidden_count hP hq (by omega) ω a₀ h₀
    have ub := hc m hm
    by exact_mod_cast (show Z.card ≤ 2 * m from by omega)
  have pw : ∀ a, p q a ≤ D * exp (-(m : ℝ)) := fun a ↦
    have lb : (m : ℝ) ≤ log (P q a) :=
      have hmq : (m : ℝ) ≤ b q := by exact_mod_cast (show m ≤ b q from by omega)
      have lg := (hP.2.2 q a).1
      by linarith [add_one_le_exp ((b q : ℝ) - 1)]
    have ep := (le_log_iff_exp_le (by exact_mod_cast (hP.2.1 q a).pos)).mp lb
    have le := (mul_le_mul_of_nonneg_left ep (hp q a)).trans (hd a)
    by rw [exp_neg, ← div_eq_mul_inv]; exact (le_div_iff₀ (exp_pos _)).mpr le
  calc
    _ = ∑ a ∈ Z, p q a := by simp [mass, Z]
    _ ≤ ∑ _a ∈ Z, D * exp (-(m : ℝ)) := sum_le_sum fun a _ ↦ pw a
    _ = (Z.card : ℝ) * (D * exp (-(m : ℝ))) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 * m * (D * exp (-(m : ℝ))) :=
      mul_le_mul_of_nonneg_right hcard (mul_nonneg hD (exp_pos _).le)
    _ = D * (2 * m * exp (-(m : ℝ))) := by ring
    _ ≤ D * (10 * tailBound K) := mul_le_mul_of_nonneg_left (decay (mem_Ico.mp hm).1) hD
    _ = 10 * D * tailBound K := by ring

/-- Atom weights restricted to a global event, without normalization. -/
def onEvent {α : Type*} (w : α → ℝ) (G : α → Prop) (a : α) : ℝ :=
  if G a then w a else 0

private lemma event_mass {α : Type*} [Fintype α] (w : α → ℝ) (G E : α → Prop) :
    mass (onEvent w G) E = mass w (fun a ↦ G a ∧ E a) := by
  simp [mass, onEvent, sum_filter, ← ite_and, and_comm]

private lemma mass_mono {α : Type*} [Fintype α] {w : α → ℝ}
    (hw : ∀ a, 0 ≤ w a) {E F : α → Prop} (h : ∀ a, E a → F a) :
    mass w E ≤ mass w F :=
  sum_le_sum_of_subset_of_nonneg
    (fun a ha ↦ mem_filter.mpr ⟨mem_univ _, h a (mem_filter.mp ha).2⟩)
    (fun a _ _ ↦ hw a)

private lemma relative_spread (G : (∀ q, Ω q) → Prop) {q : ι}
    (hp : ∀ q a, 0 ≤ p q a) (hq : 0 < ∑ a, p q a)
    (hC : 0 ≤ C) (hR : 0 < R)
    (hr : ∀ ω, ∀ a, G (Function.update ω q a) →
      R ≤ mass (p q) (fun z ↦ G (Function.update ω q z)))
    (hs : ∀ t : ℝ, mass (p q) (fun a ↦ |x q a - t| ≤ B + 1) ≤ C) :
    spread (onEvent (joint p) G) x q B (C / R * mass (joint p) G) :=
  fun E hE ↦ (event_mass _ _ _).trans_le <| relative_bound hp q hq G E fun ω ↦
    let A := fun a ↦ G (Function.update ω q a)
    let F := fun a ↦ E (Function.update ω q a)
    if ha : ∃ a, A a then
      ha.elim fun a ha ↦ (hE ω).elim fun t ht ↦
        calc
          _ ≤ mass (p q) (fun z ↦ |x q z - t| ≤ B + 1) :=
            mass_mono (hp q) (fun z hz ↦ ht z hz.2)
          _ ≤ C := hs t
          _ = C / R * R := (div_mul_cancel₀ _ hR.ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (hr ω a ha) (div_nonneg hC hR.le)
    else
      have hh : ∀ a, ¬ G (Function.update ω q a) := fun a e ↦ ha ⟨a, e⟩
      by simp [mass, hh]

private lemma no_repeat_spread (hP : primeBlocks b P) (hc : counts b i K J)
    (hp : ∀ q a, 0 ≤ p q a) (hD : 0 ≤ D)
    {q : ι} (hq : b q = i + m) (hm : m ∈ Ico (K + 1) (J - i + 1))
    (hd : ∀ a, p q a * P q a ≤ D) (hr : R ≤ ∑ a, p q a)
    (hR : 10 * D * tailBound K < R) :
    spread (onEvent (joint p) (distinct P)) (logs P) q (width i H)
      (primeConstant H D / (R - 10 * D * tailBound K) * mass (joint p) (distinct P) *
        exp (-(m : ℝ))) :=
  have hpq : 0 < ∑ a, p q a :=
    (lt_of_le_of_lt (mul_nonneg (mul_nonneg (by norm_num) hD) (tail_pos K).le) hR).trans_le hr
  have he : ∀ ω, ∀ a, distinct P (Function.update ω q a) →
      R - 10 * D * tailBound K ≤ mass (p q) (fun z ↦ distinct P (Function.update ω q z)) :=
    fun ω a ha ↦
      have bad := forbidden_weight hP hc hp hD hq hm hd ω a ha
      have eq : mass (p q) (fun z ↦ distinct P (Function.update ω q z)) +
          mass (p q) (fun z ↦ ¬ distinct P (Function.update ω q z)) = ∑ a, p q a :=
        by simpa [mass] using (sum_filter_add_sum_filter_not (univ : Finset (Ω q))
            (fun z ↦ distinct P (Function.update ω q z)) (p q))
      by linarith only [hr, bad, eq]
  have C := prime_small (H := H) hP hp hD hd hq
  have bound := relative_spread (distinct P) hp hpq
    (mul_nonneg (prim_nn (H := H) hD) (exp_pos _).le) (sub_pos.mpr hR) he C
  (show primeConstant H D * exp (-(m : ℝ)) / (R - 10 * D * tailBound K) *
      mass (joint p) (distinct P) =
      primeConstant H D / (R - 10 * D * tailBound K) * mass (joint p) (distinct P) *
        exp (-(m : ℝ)) from by ring) ▸ bound

/-- Weighted sampling without replacement, with a linear loss for excluding previously
used primes. No lower cutoff on K or normalization of the atom weights is required. -/
theorem distinct_localization (hb : ∀ q, b q ≤ J) (hc : counts b i K J) (hH : cap b i H)
    (hP : primeBlocks b P) (hp : ∀ q a, 0 ≤ p q a)
    (hD : 0 ≤ D) (hd : ∀ q, i + K < b q → ∀ a, p q a * P q a ≤ D)
    (hr : ∀ q, i + K < b q → R ≤ ∑ a, p q a) :
    R * mass (joint p) (fun ω ↦ distinct P ω ∧ ¬ localized b i K J (values (logs P) ω)) ≤
      (primeConstant H D + 10 * D) * tailBound K * mass (joint p) (distinct P) :=
  let G := distinct P
  let F := fun ω ↦ ¬ localized b i K J (values (logs P) ω)
  let M := mass (joint p) G
  let A := mass (joint p) (fun ω ↦ G ω ∧ F ω)
  let δ := 10 * D * tailBound K
  have nn : ∀ ω, 0 ≤ joint p ω := fun _ ↦ prod_nonneg fun q _ ↦ hp q _
  have hM : 0 ≤ M := sum_nonneg fun _ _ ↦ nn _
  have hA : 0 ≤ A := sum_nonneg fun _ _ ↦ nn _
  have hδ : 0 ≤ δ := mul_nonneg (mul_nonneg (by norm_num) hD) (tail_pos _).le
  have hsub : A ≤ M := mass_mono nn (fun _ hh ↦ hh.1)
  have step : (R - δ) * A ≤ primeConstant H D * tailBound K * M :=
    if h : δ < R then
      let c := primeConstant H D / (R - δ) * M
      have h0 : 0 ≤ c := mul_nonneg (div_nonneg (prim_nn hD) (sub_pos.mpr h).le) hM
      have hv : ∀ ω, 0 ≤ onEvent (joint p) G ω := fun ω ↦ ite_nonneg (nn ω) le_rfl
      have localize : mass (onEvent (joint p) G) F ≤ c * tailBound K :=
        localization_of_spread hb hc hv (x := logs P)
          (fun q a ↦ (exp_pos _).le.trans (hP.2.2 q a).1.le)
          (B := width i H) (fun ω ↦ prefix_bound (fun q ↦ (hP.2.2 q (ω q)).2) hH) h0
          (fun m hm q hq ↦
            have late : i + K < b q := by have := (mem_Ico.mp hm).1; omega
            no_repeat_spread hP hc hp hD hq hm (hd q late) (hr q late) h)
      have eq : A = mass (onEvent (joint p) G) F := (event_mass _ _ _).symm
      have id : (R - δ) * (c * tailBound K) = primeConstant H D * tailBound K * M :=
        calc
          _ = ((R - δ) * (primeConstant H D / (R - δ))) * (tailBound K * M) :=
            by unfold c; ring
          _ = _ := by rw [mul_div_cancel₀ _ (sub_pos.mpr h).ne', mul_assoc]
      (mul_le_mul_of_nonneg_left (eq.trans_le localize) (sub_pos.mpr h).le).trans_eq id
    else (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt h)) hA).trans
      (mul_nonneg (mul_nonneg (prim_nn hD) (tail_pos _).le) hM)
  calc
    _ = (R - δ) * A + δ * A := by change R * A = _; ring
    _ ≤ primeConstant H D * tailBound K * M + δ * M :=
      add_le_add step (mul_le_mul_of_nonneg_left hsub hδ)
    _ = (primeConstant H D + 10 * D) * tailBound K * M := by unfold δ; ring

end DistinctDraws

section RootOdds

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ q, Fintype (Ω q)]

variable {b : ι → ℕ} {i K J m : ℕ} {B C : ℝ} {p x : ∀ q, Ω q → ℝ}

variable {P : ∀ q, Ω q → ℕ} {H : ℕ} {R : ℝ}

open Polynomial

/-- Distinct roots modulo a prime. The value at a nonprime is unused. -/
def rho (f : ℤ[X]) (p : ℕ) : ℕ :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    (univ.filter fun a : ZMod p ↦ (f.map (Int.castRingHom (ZMod p))).eval a = 0).card
  else 0

/-- The odds of divisibility, before normalization and conditioning on a block count. -/
def odds (f : ℤ[X]) (p : ℕ) : ℝ := (rho f p : ℝ) / ((p : ℝ) - rho f p)

def rootWeight (f : ℤ[X]) (P : ∀ q, Ω q → ℕ) (q : ι) (a : Ω q) : ℝ :=
  odds f (P q a)

variable {f : ℤ[X]}

theorem rho_le_degree (hf : Irreducible f) (hdeg : f.natDegree ≠ 0)
    {l : ℕ} (hl : l.Prime) : rho f l ≤ f.natDegree :=
  letI : Fact l.Prime := ⟨hl⟩
  let g := f.map (Int.castRingHom (ZMod l))
  have nz : g ≠ 0 := fun hz ↦
    have coeff : ∀ n, (l : ℤ) ∣ f.coeff n :=
      fun n ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd (f.coeff n) l).mp <|
        by simpa [g, coeff_map] using congrArg (fun p : (ZMod l)[X] ↦ p.coeff n) hz
    have h := hf.isPrimitive hdeg (l : ℤ) ((C_dvd_iff_dvd_coeff _ _).mpr coeff)
    hl.ne_one (Int.isUnit_iff_natAbs_eq.mp h)
  have eq : (univ.filter fun a : ZMod l ↦ g.eval a = 0) = g.roots.toFinset :=
    Finset.ext fun a ↦ by simp [mem_roots nz, IsRoot]
  calc
    _ = g.roots.toFinset.card := by simpa [rho, hl, g] using congrArg Finset.card eq
    _ ≤ g.roots.card := Multiset.toFinset_card_le _
    _ ≤ _ := card_roots_map_le_natDegree f

private lemma odds_bound (hf : Irreducible f) (hdeg : f.natDegree ≠ 0)
    {l : ℕ} (hl : l.Prime) (h : 2 * f.natDegree ≤ l) :
    0 ≤ odds f l ∧ odds f l * l ≤ 2 * (f.natDegree : ℝ) :=
  have hr : (rho f l : ℝ) ≤ f.natDegree := Nat.cast_le.mpr (rho_le_degree hf hdeg hl)
  have hd : 2 * (f.natDegree : ℝ) ≤ l := by exact_mod_cast h
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl.pos
  have pos : 0 < (l : ℝ) - rho f l := by linarith
  have aux : (l : ℝ) ≤ 2 * ((l : ℝ) - rho f l) := by linarith
  have ub : (rho f l : ℝ) * l ≤ 2 * f.natDegree * ((l : ℝ) - rho f l) :=
    (mul_le_mul hr aux hl'.le (Nat.cast_nonneg _)).trans_eq (by ring)
  ⟨div_nonneg (Nat.cast_nonneg _) pos.le,
    by rw [odds, div_mul_eq_mul_div]; exact (div_le_iff₀ pos).mpr ub⟩

/-- Uniform fixed-count estimate for the root-odds law of an irreducible integer polynomial.
Each label may have its own finite prime alphabet. Distinctness is enforced in both sums. -/
theorem polynomial_localization (hf : Irreducible f) (hdeg : 2 ≤ f.natDegree)
    (hb : ∀ q, b q ≤ J) (hc : counts b i K J) (hH : cap b i H)
    (hP : primeBlocks b P) (hlarge : ∀ q a, 2 * f.natDegree ≤ P q a)
    (hr : ∀ q, i + K < b q → R ≤ ∑ a, odds f (P q a)) :
    R * mass (joint (rootWeight f P))
        (fun ω ↦ distinct P ω ∧ ¬ localized b i K J (values (logs P) ω)) ≤
      (primeConstant H (2 * f.natDegree) + 20 * f.natDegree) * tailBound K *
        mass (joint (rootWeight f P)) (distinct P) :=
  have aux := fun q a ↦ odds_bound hf (by omega) (hP.2.1 q a) (hlarge q a)
  have bound := distinct_localization (p := rootWeight f P) hb hc hH hP
    (fun q a ↦ (aux q a).1) (show (0 : ℝ) ≤ 2 * f.natDegree from by positivity)
    (fun q _ a ↦ (aux q a).2) hr
  by simpa only [show 10 * (2 * (f.natDegree : ℝ)) = 20 * f.natDegree from by ring] using bound

end RootOdds

section Admissibility

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ q, Fintype (Ω q)]

variable {b : ι → ℕ} {i K J m : ℕ} {B C : ℝ} {p x : ∀ q, Ω q → ℝ}

variable {P : ∀ q, Ω q → ℕ} {H : ℕ} {R : ℝ}

open Polynomial

/-- Full admissibility uses every sufficiently long interval, as in (12). -/
def admissible (b : ι → ℕ) (K J H : ℕ) (A : Finset ι) : Prop :=
  (∀ j ≤ J, (A.filter fun q ↦ b q = j).card ≤ H) ∧
  ∀ t m : ℕ, K ≤ m → t + m ≤ J → 99 * m ≤ 100 * (band b t m ∩ A).card

def admitted (b : ι → ℕ) (K J H : ℕ) : Finset (Finset ι) :=
  (univ : Finset ι).powerset.filter (admissible b K J H)

/-- A simultaneous failure, allowing the weights to depend on the whole draw. -/
def exceeds (b : ι → ℕ) (i K J H : ℕ) (y : ι → ℝ) : Prop :=
  ∃ w : ι → ℝ, (∀ q, w q ∈ Set.Icc (0 : ℝ) 1) ∧
    delta (first b (i + K)).powerset y w < delta (admitted b K J H) y w

/-- A finite version of the exceptional set estimate for (15) under the root-odds law.
The reference index is arbitrary, so in particular it may maximize a statistic of the
fixed block counts. -/
theorem polynomial_delta {f : ℤ[X]} (hf : Irreducible f) (hdeg : 2 ≤ f.natDegree)
    (hb : ∀ q, b q ≤ J) (hc : counts b i K J) (hH : cap b i H)
    (hP : primeBlocks b P) (hlarge : ∀ q a, 2 * f.natDegree ≤ P q a)
    (hR : 0 ≤ R) (hr : ∀ q, i + K < b q → R ≤ ∑ a, odds f (P q a)) :
    R * mass (joint (rootWeight f P))
        (fun ω ↦ distinct P ω ∧ exceeds b i K J H (values (logs P) ω)) ≤
      (primeConstant H (2 * f.natDegree) + 20 * f.natDegree) * tailBound K *
        mass (joint (rootWeight f P)) (distinct P) :=
  have dense_all : ∀ A ∈ admitted b K J H, dense b i K J A :=
    fun _ ha m hm ↦
      have le := mem_Ico.mp hm
      (mem_filter.mp ha).2.2 i m (by omega) (by omega)
  have fail : ∀ y, exceeds b i K J H y → ¬ localized b i K J y :=
    fun _ e h ↦ e.elim fun _ he ↦ he.2.not_ge (delta_le h dense_all he.1)
  have nn : ∀ ω, 0 ≤ joint (rootWeight f P) ω :=
    fun _ ↦ prod_nonneg fun q _ ↦
      (odds_bound hf (by omega) (hP.2.1 q _) (hlarge q _)).1
  (mul_le_mul_of_nonneg_left
    (mass_mono nn (fun ω h ↦ ⟨h.1, fail _ h.2⟩)) hR).trans
      (polynomial_localization hf hdeg hb hc hH hP hlarge hr)

end Admissibility

end DivisorWindows
