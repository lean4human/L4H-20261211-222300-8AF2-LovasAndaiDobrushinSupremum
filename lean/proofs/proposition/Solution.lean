import Target

open Matrix
open scoped CStarAlgebra ComplexOrder MatrixOrder

abbrev QM := Matrix (Fin 2) (Fin 2) ℂ
abbrev QA := CStarMatrix (Fin 2) (Fin 2) ℂ
abbrev QChan := CompletelyPositiveMap QA QA
abbrev QState := {ρ : QA // 0 ≤ ρ ∧ Matrix.trace ρ = 1}

noncomputable def qAct (Q : QChan) (X : QM) : QM :=
  CStarMatrix.ofMatrix.symm (Q (CStarMatrix.ofMatrix X))

noncomputable def qNorm (X : QM) : ℝ := (CFC.sqrt (Xᴴ * X)).trace.re

noncomputable def qVal (a f : ℝ) :=
  Real.sqrt ((1-a)*f) + Real.sqrt (a*(1-f))

def qOk (Q : QChan) (a f : ℝ) :=
  (∀ X : QA, Matrix.trace (Q X) = Matrix.trace X) ∧
  qAct Q (Matrix.single 0 0 1) 0 0 = (a : ℂ) ∧
  qAct Q (Matrix.single 0 0 1) 1 1 = 1 - (a : ℂ) ∧
  qAct Q (Matrix.single 1 1 1) 0 0 = (f : ℂ) ∧
  qAct Q (Matrix.single 1 1 1) 1 1 = 1 - (f : ℂ)

lemma qAct_pos (Q : QChan) {X : QM} (hX : 0 ≤ X) : 0 ≤ qAct Q X := by
  let e : QM ≃⋆ₐ[ℂ] QA := CStarMatrix.ofMatrixStarAlgEquiv
  exact map_nonneg e.symm (map_nonneg Q (map_nonneg e hX))

lemma qAct_line (Q : QChan) (A X : QM) (t : ℂ) :
    qAct Q (A + t • X) = qAct Q A + t • qAct Q X := by
  let e : QM ≃ₗ[ℂ] QA := CStarMatrix.ofMatrixₗ
  change e.symm (Q (e (A + t • X))) = e.symm (Q (e A)) + t • e.symm (Q (e X))
  rw [map_add, map_smul, map_add, map_smul, map_add, map_smul]

lemma qSquare (X : QM) : X * X = X.trace • X - X.det • (1 : QM) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

lemma qPositive {X : QM} {r : ℝ} (h : Xᴴ = X) (ht : X.trace = (r : ℂ))
    (hr : 0 < r) (hd : X.det = 0) : 0 ≤ X := by
  have hX := Matrix.posSemidef_conjTranspose_mul_self X
  rw [h, qSquare, ht, hd, zero_smul, sub_zero] at hX
  have hp : (0:ℂ) ≤ (r:ℂ) := by exact_mod_cast hr.le
  have u := hX.smul (inv_nonneg.mpr hp)
  rw [inv_smul_smul₀ (by exact_mod_cast hr.ne' : (r:ℂ) ≠ 0)] at u
  exact u.nonneg

lemma qTraceZero {X : QM} (h : Xᴴ = X) (ht : X.trace = 0) :
    ∃ r : ℝ, 0 ≤ r ∧ X.det = -((r:ℂ)^2) ∧ qNorm X = 2*r := by
  have sq : Xᴴ * X = (-X.det) • (1 : QM) := by
    rw [h, qSquare, ht, zero_smul, zero_sub, neg_smul]
  have hp := Matrix.posSemidef_conjTranspose_mul_self X
  rw [sq] at hp
  have hn : 0 ≤ -X.det := by
    simpa using (show 0 ≤ ((-X.det) • (1 : QM)) 0 0 from hp.diag_nonneg)
  obtain ⟨hr, hi⟩ := Complex.nonneg_iff.mp hn
  let r := Real.sqrt (-X.det).re
  have r2 : (r:ℂ)^2 = -X.det := by
    rw [← Complex.ofReal_pow, show r^2 = (-X.det).re from Real.sq_sqrt hr]
    exact Complex.ext rfl hi
  have h0 : 0 ≤ r := Real.sqrt_nonneg _
  have pos : 0 ≤ (r:ℂ) • (1 : QM) :=
    (Matrix.PosSemidef.one.smul (show (0:ℂ) ≤ r by exact_mod_cast h0)).nonneg
  have rt : CFC.sqrt (Xᴴ * X) = (r:ℂ) • (1 : QM) := by
    rw [sq, CFC.sqrt_eq_iff _ _ hp.nonneg pos, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      smul_smul, ← pow_two, r2]
  refine ⟨r, h0, by rw [r2, neg_neg], ?_⟩
  rw [qNorm, rt]
  norm_num [Matrix.trace_smul, Matrix.trace_fin_two]
  ring

noncomputable def qCross (A X : QM) :=
  (A 0 0 * X 1 1 + X 0 0 * A 1 1 - A 0 1 * X 1 0 - X 0 1 * A 1 0).re

lemma qDet_line (A X : QM) (t : ℝ) :
    (A + (t:ℂ) • X).det.re = A.det.re + t * qCross A X + t^2 * X.det.re := by
  simp [Matrix.det_fin_two, qCross, Complex.mul_re, Complex.mul_im]
  ring

lemma qReal_det (M : QM) (hM : Mᴴ = M) (h : M.det.re = 0) : M.det = 0 := by
  have hd := congrArg Matrix.det hM
  rw [Matrix.det_conjTranspose] at hd
  exact Complex.ext h (Complex.conj_eq_iff_im.mp hd)

lemma qRoot (A p b : ℝ) (ha : 0 < A) (hp : 0 < p) :
    ∃ t : ℝ, 0 < t ∧ p + t*b - t^2*A = 0 := by
  have hb : 0 ≤ b^2 + 4*A*p := by positivity
  have hs := Real.sq_sqrt hb
  have hn := Real.sqrt_nonneg (b^2 + 4*A*p)
  have hz : 0 < b + Real.sqrt (b^2 + 4*A*p) := by
    nlinarith [mul_pos ha hp]
  refine ⟨(b + Real.sqrt (b^2 + 4*A*p))/(2*A), by positivity, ?_⟩
  set y := Real.sqrt (b^2 + 4*A*p)
  field_simp
  nlinarith [hs]

lemma qEndpoints (A B p b u v : ℝ) (ha : 0 < A) (hp : 0 < p)
    (h : ∀ t : ℝ, p + t*b - t^2*A = 0 → 0 ≤ u + t*v - t^2*B) :
    p*B ≤ A*u := by
  have step (t : ℝ) (ht : p + t*b - t^2*A = 0) :
      0 ≤ A*u - p*B + t*(A*v - b*B) := by
    have he := mul_nonneg ha.le (h t ht)
    linarith only [he, congrArg (fun x : ℝ => B*x) ht]
  rcases le_total (A*v - b*B) 0 with hn | hn
  · obtain ⟨t,ht,he⟩ := qRoot A p b ha hp
    linarith only [step t he, mul_nonpos_of_nonneg_of_nonpos ht.le hn]
  · obtain ⟨t,ht,he⟩ := qRoot A p (-b) ha hp
    have hn' : p + -t*b - (-t)^2*A = 0 := by linarith
    linarith only [step (-t) hn', mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) hn]

noncomputable def qBase (p : ℝ) : QM :=
  (p:ℂ) • Matrix.single 0 0 1 + Matrix.single 1 1 1

lemma qBase_diag {a f : ℝ} {Q : QChan} (hQ : qOk Q a f) {p : ℝ} (hp : 0 < p) :
    (qAct Q (qBase p)).det.re ≤ (a*p+f)*((1-a)*p+(1-f)) := by
  let Y := qAct Q (qBase p)
  have hY : Yᴴ = Y := by
    have hp' : (0:ℂ) ≤ p := by exact_mod_cast hp.le
    have hd : qBase p = Matrix.diagonal ![(p:ℂ), 1] := by
      ext i j : 1
      fin_cases i <;> fin_cases j <;> simp [qBase]
    have hb : 0 ≤ qBase p := by
      rw [hd, Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_diagonal_iff]
      intro i
      fin_cases i <;> simp [hp']
    exact (Matrix.nonneg_iff_posSemidef.mp (qAct_pos Q hb)).isHermitian
  have h01 : Y 1 0 = star (Y 0 1) := (congrArg (fun X : QM => X 1 0) hY).symm
  have hv : Y = qAct Q (Matrix.single 1 1 1) + (p:ℂ) • qAct Q (Matrix.single 0 0 1) := by
    unfold Y qBase
    rw [add_comm, qAct_line]
  obtain ⟨_,h00,h11,h00',h11'⟩ := hQ
  change Y.det.re ≤ _
  rw [Matrix.det_fin_two, h01]
  have hd : Y 0 0 = (f:ℂ) + p*a := by rw [hv]; simp [h00, h00']
  have he : Y 1 1 = (1-(f:ℂ)) + p*(1-(a:ℂ)) := by rw [hv]; simp [h11, h11']
  rw [hd, he]
  simp [Complex.mul_re, Complex.mul_im]
  nlinarith [sq_nonneg (Y 0 1).re, sq_nonneg (Y 0 1).im]

lemma qPencil {Q : QChan} {a f : ℝ} (hQ : qOk Q a f)
    {X : QM} (hx : Xᴴ = X) (ht : X.trace = 0)
    {r s : ℝ} (hr : 0 < r) (hd : X.det = -(r:ℂ)^2)
    (hs : (qAct Q X).det = -(s:ℂ)^2) (p : ℝ) (hp : 0 < p) :
    p*s^2 ≤ r^2*((a*p+f)*((1-a)*p+(1-f))) := by
  have hb : (qBase p)ᴴ = qBase p := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [qBase]
  have htr : (qBase p).trace = (p:ℂ)+1 := by simp [qBase]
  have hd₀ : (qBase p).det.re = p := by simp [Matrix.det_fin_two, qBase]
  have hd₁ : X.det.re = -r^2 := by rw [hd, ← Complex.ofReal_pow, Complex.neg_re, Complex.ofReal_re]
  have hd₂ : (qAct Q X).det.re = -s^2 := by rw [hs, ← Complex.ofReal_pow, Complex.neg_re, Complex.ofReal_re]
  apply le_trans _ (mul_le_mul_of_nonneg_left (qBase_diag hQ hp) (sq_nonneg r))
  apply qEndpoints _ _ _ (qCross (qBase p) X) _
    (qCross (qAct Q (qBase p)) (qAct Q X)) (sq_pos_of_pos hr) hp
  intro t h
  have hm : (qBase p + (t:ℂ) • X)ᴴ = qBase p + (t:ℂ) • X := by simp [hx, hb]
  have hp' : 0 ≤ qBase p + (t:ℂ) • X := by
    apply qPositive hm (r := p+1)
    · simp [htr, ht]
    · positivity
    · apply qReal_det _ hm
      rw [qDet_line, hd₀, hd₁]
      linarith
  have hg := (Complex.nonneg_iff.mp
    (Matrix.nonneg_iff_posSemidef.mp (qAct_pos Q hp')).det_nonneg).1
  rw [qAct_line, qDet_line, hd₂] at hg
  linarith

lemma qQuad (L R K H : ℝ) (hl : 0 ≤ L) (hb : 0 ≤ R) (hh : 0 ≤ H)
    (he : H^2 = L*R) (h : ∀ x : ℝ, 0 < x → K*x ≤ L*x^2+R) : K ≤ 2*H := by
  by_contra! hc
  have hk : 0 < K := by linarith
  rcases hl.eq_or_lt with hz | hz
  · have g := h ((R+1)/K) (by positivity)
    rw [← hz, zero_mul, zero_add, mul_div_cancel₀ _ hk.ne'] at g
    linarith
  · have g := h (K/(2*L)) (by positivity)
    field_simp at g
    nlinarith [mul_pos (sub_pos.mpr hc) (show 0 < K+2*H by positivity)]

lemma qVal_pos {a f : ℝ} : 0 ≤ qVal a f := by unfold qVal; positivity

lemma qOptimize {a f r s : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hf : 0 ≤ f) (hf' : f ≤ 1)
    (hr : 0 < r) (h : ∀ p : ℝ, 0 < p →
      p*s^2 ≤ r^2*((a*p+f)*((1-a)*p+(1-f)))) :
    s ≤ r * qVal a f := by
  have hua := sub_nonneg.mpr ha'
  have huf := sub_nonneg.mpr hf'
  let u := Real.sqrt ((1-a)*f)
  let v := Real.sqrt (a*(1-f))
  have hu : u^2 = (1-a)*f := Real.sq_sqrt (by positivity)
  have hv : v^2 = a*(1-f) := Real.sq_sqrt (by positivity)
  have hc : s^2-r^2*((1-a)*f+a*(1-f)) ≤ 2*(r^2*u*v) := by
    apply qQuad (r^2*a*(1-a)) (r^2*f*(1-f)) _ _ (by positivity) (by positivity)
      (by unfold u v; positivity)
    · rw [mul_pow, mul_pow (r^2), hu, hv]
      ring
    · intro x hx
      linarith only [h x hx]
  have hb : s^2 ≤ (r * (u+v))^2 := by
    rw [mul_pow, add_sq, hu, hv]
    linarith
  change s ≤ r * (u+v)
  have hn : 0 ≤ r * (u+v) := mul_nonneg hr.le qVal_pos
  nlinarith

noncomputable def qIn (ρ : QState) : QM := CStarMatrix.ofMatrix.symm ρ.val

lemma qStateFacts (ρ : QState) : (qIn ρ)ᴴ = qIn ρ ∧ (qIn ρ).trace = 1 := by
  let e : QM ≃⋆ₐ[ℂ] QA := CStarMatrix.ofMatrixStarAlgEquiv
  have h : 0 ≤ qIn ρ := map_nonneg e.symm ρ.property.1
  exact ⟨(Matrix.nonneg_iff_posSemidef.mp h).isHermitian, ρ.property.2⟩

lemma qImage (Q : QChan) {a f : ℝ} (hQ : qOk Q a f) (ρ : QState) :
    (qAct Q (qIn ρ))ᴴ = qAct Q (qIn ρ) ∧ (qAct Q (qIn ρ)).trace = 1 := by
  let e : QM ≃⋆ₐ[ℂ] QA := CStarMatrix.ofMatrixStarAlgEquiv
  have h : 0 ≤ qAct Q (qIn ρ) := map_nonneg e.symm (map_nonneg Q ρ.property.1)
  exact ⟨(Matrix.nonneg_iff_posSemidef.mp h).isHermitian, (hQ.1 ρ.val).trans ρ.property.2⟩

noncomputable def qRatio (Q : QChan) (ρ σ : QState) :=
  qNorm (qAct Q (qIn ρ) - qAct Q (qIn σ)) / qNorm (qIn ρ - qIn σ)

def qSet (Q : QChan) : Set ℝ := {z | ∃ ρ σ : QState, ρ ≠ σ ∧ z = qRatio Q ρ σ}

lemma qUpper {a f : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hf : 0 ≤ f) (hf' : f ≤ 1)
    {Q : QChan} (hQ : qOk Q a f) : qVal a f ∈ upperBounds (qSet Q) := by
  rintro _ ⟨ρ, σ, _, rfl⟩
  let X := qIn ρ - qIn σ
  have hX : Xᴴ = X := by simp [X, (qStateFacts ρ).1, (qStateFacts σ).1]
  have hT : X.trace = 0 := by simp [X, (qStateFacts ρ).2, (qStateFacts σ).2]
  have hY : qAct Q (qIn ρ) - qAct Q (qIn σ) = qAct Q X := by
    unfold X
    simpa [sub_eq_add_neg] using (qAct_line Q (qIn ρ) (qIn σ) (-1)).symm
  have hy : (qAct Q X)ᴴ = qAct Q X := by
    rw [← hY, Matrix.conjTranspose_sub, (qImage Q hQ ρ).1, (qImage Q hQ σ).1]
  have hu : (qAct Q X).trace = 0 := by
    rw [← hY, Matrix.trace_sub, (qImage Q hQ ρ).2, (qImage Q hQ σ).2, sub_self]
  obtain ⟨r,hr,hd,hn⟩ := qTraceZero hX hT
  obtain ⟨s,_,hs,hn'⟩ := qTraceZero hy hu
  rw [qRatio, hY, hn', hn]
  rcases hr.eq_or_lt with h | h
  · rw [← h, mul_zero, div_zero]
    exact qVal_pos
  · have hg := qOptimize ha ha' hf hf' h (qPencil hQ hX hT h hd hs)
    apply (div_le_iff₀ (by positivity : 0 < 2*r)).mpr
    linarith

-- Each matrix amplification is a sum of two conjugations by block diagonals.
noncomputable def qKraus (A B : QA) : QChan where
  toFun X := A * X * star A + B * X * star B
  map_add' X Y := by simp only [mul_add, add_mul]; abel
  map_smul' t X := by simp [smul_add]
  map_cstarMatrix_nonneg' k M hM := by
    let D (C : QA) : CStarMatrix (Fin k) (Fin k) QA :=
      CStarMatrix.ofMatrix (Matrix.diagonal fun _ => C)
    have h (C : QA) (i j : Fin k) :
        (D C * M * star (D C)) i j = C * M i j * star C := by
      change (Matrix.diagonal (fun _ : Fin k => C) * CStarMatrix.ofMatrix.symm M *
        (Matrix.diagonal (fun _ : Fin k => C))ᴴ) i j = _
      rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
      rfl
    have he := add_nonneg (star_right_conjugate_nonneg hM (D A))
      (star_right_conjugate_nonneg hM (D B))
    convert he using 1
    ext i j : 1
    change (A * M i j * star A + B * M i j * star B) =
      (D A * M * star (D A)) i j + (D B * M * star (D B)) i j
    rw [h, h]

noncomputable def qS (r : ℝ) : ℂ := (Real.sqrt r : ℂ)

lemma qS_sq {r : ℝ} (hr : 0 ≤ r) : qS r ^ 2 = (r : ℂ) := by
  unfold qS
  rw [← Complex.ofReal_pow, Real.sq_sqrt hr]

noncomputable def qA (a f : ℝ) : QM := !![qS a, 0; 0, qS (1-f)]
noncomputable def qB (a f : ℝ) : QM := !![0, qS f; qS (1-a), 0]
noncomputable def qEndpoint (a f : ℝ) :=
  qKraus (CStarMatrix.ofMatrix (qA a f)) (CStarMatrix.ofMatrix (qB a f))

lemma qFormula {a f : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hf : 0 ≤ f) (hf' : f ≤ 1)
    (X : QM) :
    qAct (qEndpoint a f) X =
    !![(a:ℂ) * X 0 0 + f * X 1 1, qS a * qS (1-f) * X 0 1 + qS (1-a) * qS f * X 1 0;
       qS a * qS (1-f) * X 1 0 + qS (1-a) * qS f * X 0 1,
       (1-(a:ℂ))*X 0 0 + (1-(f:ℂ))*X 1 1] := by
  change qA a f * X * (qA a f)ᴴ + qB a f * X * (qB a f)ᴴ = _
  have hreal (x : ℝ) : star (qS x) = qS x := by simp [qS]
  have hu := qS_sq (sub_nonneg.mpr ha')
  have hv := qS_sq (sub_nonneg.mpr hf')
  push_cast at hu hv
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;>
    simp [qA, qB, hreal, -Complex.star_def]
  · linear_combination X 0 0 * qS_sq ha + X 1 1 * qS_sq hf
  · ring
  · ring
  · linear_combination X 0 0 * hu + X 1 1 * hv

lemma qEndpoint_ok {a f : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hf : 0 ≤ f) (hf' : f ≤ 1) :
    qOk (qEndpoint a f) a f := by
  constructor
  · intro X
    change (qAct (qEndpoint a f) (CStarMatrix.ofMatrix.symm X)).trace =
      (CStarMatrix.ofMatrix.symm X).trace
    rw [qFormula ha ha' hf hf']
    simp [Matrix.trace_fin_two]
    ring
  · simp [qFormula ha ha' hf hf']

noncomputable def qPol (x : ℝ) : QM := !![1/2, (x:ℂ)/2; (x:ℂ)/2, 1/2]

noncomputable def qPure (x : ℝ) (h : x^2 = 1) : QState := by
  let e : QM ≃⋆ₐ[ℂ] QA := CStarMatrix.ofMatrixStarAlgEquiv
  have ht : (qPol x).trace = 1 := by norm_num [qPol, Matrix.trace_fin_two]
  refine ⟨e (qPol x), map_nonneg e ?_, ht⟩
  apply qPositive (r := 1)
  · ext i j : 1
    fin_cases i <;> fin_cases j <;> norm_num [qPol]
  · simpa using ht
  · norm_num
  · have he : (x:ℂ)^2 = 1 := by exact_mod_cast h
    simp [qPol, Matrix.det_fin_two]
    linear_combination -he/4

lemma qNorm_swap {t : ℝ} (ht : 0 ≤ t) :
    qNorm !![0, (t:ℂ); (t:ℂ), 0] = 2*t := by
  let M : QM := !![0, (t:ℂ); (t:ℂ), 0]
  have hm : Mᴴ = M := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [M]
  have htr : M.trace = 0 := by simp [M]
  obtain ⟨r,hr,hd,hn⟩ := qTraceZero hm htr
  have he : r^2 = t^2 := by
    have hdet : M.det = -(t:ℂ)^2 := by simp [M, Matrix.det_fin_two, pow_two]
    rw [hdet, neg_inj] at hd
    exact_mod_cast hd.symm
  rw [show r = t by nlinarith] at hn
  exact hn

noncomputable def qPlus : QState := qPure 1 (by norm_num)
noncomputable def qMinus : QState := qPure (-1) (by norm_num)

lemma qDifferent : qPlus ≠ qMinus := by
  intro h
  have g := congrArg (fun ρ => qIn ρ 0 1) h
  change qPol 1 0 1 = qPol (-1) 0 1 at g
  norm_num [qPol] at g

lemma qReach {a f : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hf : 0 ≤ f) (hf' : f ≤ 1) :
    qVal a f ∈ qSet (qEndpoint a f) := by
  refine ⟨qPlus, qMinus, qDifferent, ?_⟩
  let Q := qEndpoint a f
  have hi : qIn qPlus - qIn qMinus = !![0, ((1:ℝ):ℂ); ((1:ℝ):ℂ), 0] := by
    change qPol 1 - qPol (-1) = _
    ext i j : 1
    fin_cases i <;> fin_cases j <;> norm_num [qPol]
  have hv : (qVal a f : ℂ) = qS (1-a)*qS f + qS a*qS (1-f) := by
    rw [qVal, Real.sqrt_mul (sub_nonneg.mpr ha'), Real.sqrt_mul ha]
    simp [qS]
  have ho : qAct Q (qIn qPlus) - qAct Q (qIn qMinus) =
      !![0, (qVal a f:ℂ); (qVal a f:ℂ), 0] := by
    change qAct (qEndpoint a f) (qPol 1) - qAct (qEndpoint a f) (qPol (-1)) = _
    rw [qFormula ha ha' hf hf', qFormula ha ha' hf hf', hv]
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [qPol] <;> ring
  change qVal a f = qRatio Q qPlus qMinus
  rw [qRatio, hi, ho, qNorm_swap qVal_pos, qNorm_swap (by norm_num : (0:ℝ) ≤ 1)]
  ring

lemma qSup {a f : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hf : 0 ≤ f) (hf' : f ≤ 1) :
    sSup {z : ℝ | ∃ Q : QChan, qOk Q a f ∧ z = sSup (qSet Q)} = qVal a f := by
  apply IsGreatest.csSup_eq
  constructor
  · have hg : IsGreatest (qSet (qEndpoint a f)) (qVal a f) :=
      ⟨qReach ha ha' hf hf', qUpper ha ha' hf hf' (qEndpoint_ok ha ha' hf hf')⟩
    exact ⟨qEndpoint a f, qEndpoint_ok ha ha' hf hf', hg.csSup_eq.symm⟩
  · rintro _ ⟨Q,hQ,rfl⟩
    exact csSup_le ⟨qRatio Q qPlus qMinus, qPlus, qMinus, qDifferent, rfl⟩
      (qUpper ha ha' hf hf' hQ)

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  dsimp only
  intro a f ha ha' hf hf'
  have hs := qSup ha ha' hf hf'
  simp only [qOk, and_assoc, qAct, qSet, qRatio, qNorm, qIn, qVal] at hs
  exact hs
