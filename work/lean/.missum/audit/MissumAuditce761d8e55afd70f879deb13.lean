import Lean
import Mathlib
/-
Beweis: Rekonstruktion von b_*, Gültigkeitsbereich und Reihen des nichtquadratischen Uhrsymbols bis zur sechsten Ordnung
Kapitel: 19
Baut auf: Funktional/Modenturm/ZweiModen/ZweiModenDynamik; Funktional/Modenturm/Uhr/GeometrieuhrSymbol
Aussage: Für d(b) = 4(1/3 + b) e^(-3b/2) - 4/3 - 3b/2 gilt d(0) = 0, d'(b) = e^(-3b/2)(2 - 6b) - 3/2 mit d'(0) = 1/2 und d''(b) = 9(b - 1) e^(-3b/2) < 0 für b < 1; das Taylorpolynom b/2 - 9b^2/2 + 15b^3/4 - 63b^4/32 + 243b^5/320 - 297b^6/1280 weicht für |b| <= 2/3 um höchstens |b|^7/10 ab; d' fällt auf b <= 1 streng, hat dort genau eine Nullstelle b_max mit 0,05985092 < b_max < 0,05985093, d(b) <= d(b_max) für alle b <= 1 mit 0,01458515076 < d(b_max) < 0,01458515077, oberhalb von d(b_max) hat d(b) = Delta also keine Lösung mit b <= 1; die gedruckte Reihe b_*(Delta) = 2 Delta + 36 Delta^2 + 1236 Delta^3 + 52983 Delta^4 + 12716217/5 Delta^5 + 1307898441/10 Delta^6 invertiert das Taylorpolynom bis O(Delta^7) und d selbst bis auf |b_*|^7/10 + O(Delta^7); aus den gedruckten Reihen für C_red(pi_*, Delta) und E(b) = 1 + 243b^4/64 + 1053b^6/64 folgt die gedruckte Reihe für pi_tau^2 = 7/18 + 2C/E bis O(Delta^7), das gedruckte Polynom für h_phys quadriert sich zu dieser Reihe, h_phys(0) = -sqrt 14/6 = -P_0, und der kubische Koeffizient ist (304325280/11854080) sqrt 14 = (211337/8232) sqrt 14 = (4313/168) sqrt 14, die dritte Ableitung also (211337/1372) sqrt 14 ungleich 0.
-/



namespace GeometrieuhrReihen

open Real

noncomputable def dfun (b : ℝ) : ℝ := 4 * (1 / 3 + b) * Real.exp (-(3 * b / 2)) - 4 / 3 - 3 * b / 2

noncomputable def dstrich (b : ℝ) : ℝ := Real.exp (-(3 * b / 2)) * (2 - 6 * b) - 3 / 2

noncomputable def dpoly (b : ℝ) : ℝ :=
  b / 2 - 9 / 2 * b ^ 2 + 15 / 4 * b ^ 3 - 63 / 32 * b ^ 4 + 243 / 320 * b ^ 5 - 297 / 1280 * b ^ 6

noncomputable def bpoly (d : ℝ) : ℝ :=
  2 * d + 36 * d ^ 2 + 1236 * d ^ 3 + 52983 * d ^ 4 + 12716217 / 5 * d ^ 5
    + 1307898441 / 10 * d ^ 6

theorem d_null : dfun 0 = 0 := by
  simp [dfun]
  norm_num

theorem d_ableitung (b : ℝ) : HasDerivAt dfun (dstrich b) b := by
  have h := ((((hasDerivAt_id b).const_add (1 / 3)).const_mul 4).mul
    ((((hasDerivAt_id b).const_mul 3).div_const 2).neg.exp)).sub_const (4 / 3) |>.sub
      (((hasDerivAt_id b).const_mul 3).div_const 2)
  unfold dfun dstrich
  convert h using 1
  simp only [id, Pi.neg_apply]
  ring

theorem dstrich_null : dstrich 0 = 1 / 2 := by
  simp [dstrich]
  norm_num

theorem d_zweite (b : ℝ) : HasDerivAt dstrich (9 * (b - 1) * Real.exp (-(3 * b / 2))) b := by
  have h := ((((hasDerivAt_id b).const_mul 3).div_const 2).neg.exp.mul
    (((hasDerivAt_id b).const_mul 6).const_sub 2)).sub_const (3 / 2)
  unfold dstrich
  convert h using 1
  simp only [id, Pi.neg_apply]
  ring

theorem dstrich_stetig : Continuous dstrich := by
  unfold dstrich
  fun_prop

theorem dstrich_fallend : StrictAntiOn dstrich (Set.Iic 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Iic 1) dstrich_stetig.continuousOn
  intro b hb
  rw [interior_Iic] at hb
  rw [(d_zweite b).deriv]
  have : b - 1 < 0 := by
    have := Set.mem_Iio.mp hb
    linarith
  have he := Real.exp_pos (-(3 * b / 2))
  nlinarith

/-! Taylorschranke -/

theorem taylor_d (b : ℝ) (hb : |b| ≤ 2 / 3) : |dfun b - dpoly b| ≤ |b| ^ 7 / 10 := by
  have hb' := abs_le.mp hb
  have hx : |(-(3 * b / 2))| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hE := Real.exp_bound hx (n := 7) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hE
  norm_num at hE
  have hax : |3 * b / 2| = 3 / 2 * |b| := by
    rw [abs_div, abs_mul]
    norm_num
    ring
  rw [hax, mul_pow] at hE
  set S := 1 + -(3 * b / 2) + (3 * b / 2) ^ 2 / 2 + (-(3 * b / 2)) ^ 3 / 6
    + (3 * b / 2) ^ 4 / 24 + (-(3 * b / 2)) ^ 5 / 120 + (3 * b / 2) ^ 6 / 720 with hS
  have key : dfun b - dpoly b = 4 * (1 / 3 + b) * (Real.exp (-(3 * b / 2)) - S)
      + 81 / 1280 * b ^ 7 := by
    simp only [dfun, dpoly, hS]
    ring
  have h1 : |4 * (1 / 3 + b)| ≤ 4 := by
    rw [abs_le]
    constructor <;> linarith
  have hb7 : 0 ≤ |b| ^ 7 := by positivity
  rw [key]
  calc |4 * (1 / 3 + b) * (Real.exp (-(3 * b / 2)) - S) + 81 / 1280 * b ^ 7|
      ≤ |4 * (1 / 3 + b) * (Real.exp (-(3 * b / 2)) - S)| + |81 / 1280 * b ^ 7| := abs_add_le _ _
    _ = |4 * (1 / 3 + b)| * |Real.exp (-(3 * b / 2)) - S| + 81 / 1280 * |b| ^ 7 := by
        rw [abs_mul (4 * (1 / 3 + b)), abs_mul (81 / 1280 : ℝ) (b ^ 7), abs_pow,
          abs_of_pos (by norm_num : (0:ℝ) < 81 / 1280)]
    _ ≤ 4 * ((3 / 2) ^ 7 * |b| ^ 7 * (1 / 4410)) + 81 / 1280 * |b| ^ 7 := by
        have := mul_le_mul h1 hE (abs_nonneg _) (by norm_num)
        linarith
    _ ≤ |b| ^ 7 / 10 := by nlinarith

/-! Lage und Wert des Maximums -/

/-- Einschluss der Exponentialfunktion durch das Taylorpolynom der Ordnung n. -/
theorem exp_einschluss (x : ℝ) (hx : |x| ≤ 1) (n : ℕ) (hn : 0 < n) :
    ∑ m ∈ Finset.range n, x ^ m / m.factorial - |x| ^ n * (n.succ / (n.factorial * n))
      ≤ Real.exp x ∧
    Real.exp x ≤ ∑ m ∈ Finset.range n, x ^ m / m.factorial + |x| ^ n * (n.succ / (n.factorial * n)) := by
  have h := Real.exp_bound hx hn
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

theorem dstrich_lo : 0 < dstrich 0.05985092 := by
  have h := (exp_einschluss (-(3 * 0.05985092 / 2)) (by rw [abs_le]; constructor <;> norm_num) 6
    (by norm_num)).1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  unfold dstrich
  norm_num
  nlinarith

theorem dstrich_hi : dstrich 0.05985093 < 0 := by
  have h := (exp_einschluss (-(3 * 0.05985093 / 2)) (by rw [abs_le]; constructor <;> norm_num) 6
    (by norm_num)).2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  unfold dstrich
  norm_num
  nlinarith

theorem dfun_lo : 0.01458515076 < dfun 0.05985092 := by
  have h := (exp_einschluss (-(3 * 0.05985092 / 2)) (by rw [abs_le]; constructor <;> norm_num) 8
    (by norm_num)).1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  unfold dfun
  norm_num
  nlinarith

theorem dfun_hi : dfun 0.05985092 < 0.014585150769 := by
  have h := (exp_einschluss (-(3 * 0.05985092 / 2)) (by rw [abs_le]; constructor <;> norm_num) 8
    (by norm_num)).2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  unfold dfun
  norm_num
  nlinarith

theorem dstrich_lo_klein : dstrich 0.05985092 < 1 / 10000000 := by
  have h := (exp_einschluss (-(3 * 0.05985092 / 2)) (by rw [abs_le]; constructor <;> norm_num) 6
    (by norm_num)).2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  unfold dstrich
  norm_num
  nlinarith

/-- Mittelwertsatz für d zwischen x < y. -/
theorem d_mittelwert (x y : ℝ) (hxy : x < y) :
    ∃ c ∈ Set.Ioo x y, dfun y - dfun x = dstrich c * (y - x) := by
  obtain ⟨c, hc, h⟩ := exists_hasDerivAt_eq_slope dfun dstrich hxy
    (fun t _ => (d_ableitung t).continuousAt.continuousWithinAt) (fun t _ => d_ableitung t)
  refine ⟨c, hc, ?_⟩
  rw [h, div_mul_cancel₀ _ (sub_ne_zero.mpr hxy.ne')]

/-- Das Maximum von d auf b <= 1: eindeutige kritische Stelle, globale obere Schranke,
und Einschluss von b_max und d_max. -/
theorem maximum :
    ∃ bm, 0.05985092 < bm ∧ bm < 0.05985093 ∧ dstrich bm = 0 ∧
      (∀ b ≤ 1, dstrich b = 0 → b = bm) ∧
      (∀ b ≤ 1, dfun b ≤ dfun bm) ∧
      0.01458515076 < dfun bm ∧ dfun bm < 0.01458515077 := by
  have hlo : (0.05985092 : ℝ) ≤ 0.05985093 := by norm_num
  obtain ⟨bm, hbm, hz⟩ : ∃ bm ∈ Set.Icc (0.05985092 : ℝ) 0.05985093, dstrich bm = 0 := by
    have := intermediate_value_Icc' hlo dstrich_stetig.continuousOn
    exact this ⟨dstrich_hi.le, dstrich_lo.le⟩
  have hb1 : bm ≤ 1 := by linarith [hbm.2]
  have hne1 : bm ≠ 0.05985092 := by
    intro h
    rw [h] at hz
    linarith [dstrich_lo]
  have hne2 : bm ≠ 0.05985093 := by
    intro h
    rw [h] at hz
    linarith [dstrich_hi]
  have lt1 : 0.05985092 < bm := lt_of_le_of_ne hbm.1 (Ne.symm hne1)
  have lt2 : bm < 0.05985093 := lt_of_le_of_ne hbm.2 hne2
  have unique : ∀ b ≤ 1, dstrich b = 0 → b = bm := by
    intro b hb h0
    exact dstrich_fallend.injOn hb hb1 (h0.trans hz.symm)
  have obere : ∀ b ≤ 1, dfun b ≤ dfun bm := by
    intro b hb
    rcases lt_trichotomy b bm with h | h | h
    · obtain ⟨c, hc, e⟩ := d_mittelwert b bm h
      have : 0 ≤ dstrich c := by
        rw [← hz]
        exact (dstrich_fallend (by simp only [Set.mem_Iic]; linarith [hc.2]) hb1 hc.2).le
      nlinarith [hc.1, hc.2]
    · rw [h]
    · obtain ⟨c, hc, e⟩ := d_mittelwert bm b h
      have : dstrich c ≤ 0 := by
        rw [← hz]
        exact (dstrich_fallend hb1 (by simp only [Set.mem_Iic]; linarith [hc.2]) hc.1).le
      nlinarith [hc.1, hc.2]
  refine ⟨bm, lt1, lt2, hz, unique, obere, ?_, ?_⟩
  · linarith [obere 0.05985092 (by norm_num), dfun_lo]
  · obtain ⟨c, hc, e⟩ := d_mittelwert 0.05985092 bm lt1
    have hcd : dstrich c ≤ dstrich 0.05985092 :=
      (dstrich_fallend (by simp only [Set.mem_Iic]; norm_num) (by simp only [Set.mem_Iic]; linarith [hc.2]) hc.1).le
    have hpos : 0 ≤ dstrich c := by
      rw [← hz]
      exact (dstrich_fallend (by simp only [Set.mem_Iic]; linarith [hc.2]) hb1 hc.2).le
    have hw : bm - 0.05985092 < 0.00000001 := by linarith
    have hw0 : 0 < bm - 0.05985092 := by linarith
    have : dstrich c * (bm - 0.05985092) ≤ 1 / 10000000 * 0.00000001 := by
      have := dstrich_lo_klein
      nlinarith
    linarith [dfun_hi]

/-- Oberhalb von d_max hat d(b) = Delta keine Lösung mit b <= 1. -/
theorem keine_loesung (bm Δ : ℝ) (hmax : ∀ b ≤ 1, dfun b ≤ dfun bm) (hΔ : dfun bm < Δ) :
    ∀ b ≤ 1, dfun b ≠ Δ := by
  intro b hb h
  linarith [hmax b hb]

/-! Reiheninversion bis zur sechsten Ordnung -/

theorem inversion (d : ℝ) :
    dpoly (bpoly d) - d = d ^ 7 * ((-1486622090537853915877442804467988589387890531904231268377/1280000000) * d ^ 29 + (-43361644545930758033369293021514150859471006531935214747/320000000) * d ^ 28 + (-18820583452315988353028896117610086888485366073048731/2000000) * d ^ 27 + (-16355533420157014495474287133087133631318184425692667/32000000) * d ^ 26 + (-311613023504672789304128435317856646480261502230543/12800000) * d ^ 25 + (-179960738324413944336226458111945997268617391814891/160000000) * d ^ 24 + (-3091269014544020433269429592917823943695073569579/160000000) * d ^ 23 + (7297451778444984613546996594921485288680846601/8000000) * d ^ 22 + (786418546626243509902422857165595520756590597/8000000) * d ^ 21 + (11247567088455328161029087024391497592985533/2000000) * d ^ 20 + (4238823984690372261836890070771957678246253/16000000) * d ^ 19 + (100443014463283199952313455602230907793483/8000000) * d ^ 18 + (-16898710069796319545852898232898058621/320000) * d ^ 17 + (-2035334641164713960323217174770654467/80000) * d ^ 16 + (-63195129576095958932407039610709093/40000) * d ^ 15 + (-143342345017790513027269515667827/2000) * d ^ 14 + (-116800684098660243214363350701901/40000) * d ^ 13 + (-105414577776342594111470403501/800) * d ^ 12 + (5676958864658256924311296317/1600) * d ^ 11 + (1333545214854970176367830921/4000) * d ^ 10 + (120177581040958412302900371/8000) * d ^ 9 + (111696883142765012784063/200) * d ^ 8 + (8010970619427675273771/400) * d ^ 7 + (45622267677911343429/50) * d ^ 6 + (-19879792138304835597/400) * d ^ 5 + (-454043868512626413/200) * d ^ 4 + (-14584115124389853/200) * d ^ 3 + (-21826905504309/10) * d ^ 2 + (-277749425007/4) * d ^ 1 + (-17615319561/5)) := by
  unfold dpoly bpoly
  ring

/-- Die Reihe invertiert d selbst bis auf die Taylorschranke und O(Delta^7). -/
theorem inversion_d (d : ℝ) (hb : |bpoly d| ≤ 2 / 3) :
    |dfun (bpoly d) - d| ≤ |bpoly d| ^ 7 / 10 + |dpoly (bpoly d) - d| := by
  have h := taylor_d (bpoly d) hb
  calc |dfun (bpoly d) - d| = |(dfun (bpoly d) - dpoly (bpoly d)) + (dpoly (bpoly d) - d)| := by
        ring_nf
    _ ≤ |dfun (bpoly d) - dpoly (bpoly d)| + |dpoly (bpoly d) - d| := abs_add_le _ _
    _ ≤ |bpoly d| ^ 7 / 10 + |dpoly (bpoly d) - d| := by linarith

/-! Wurzelreihe des Uhrimpulses und Nichtquadratik -/

noncomputable def Cpoly (d : ℝ) : ℝ :=
  7 / 9 * d - 121 / 72 * d ^ 2 - 4667 / 72 * d ^ 3 - 765493 / 288 * d ^ 4
    - 273377929 / 2160 * d ^ 5 - 168085174147 / 25920 * d ^ 6

noncomputable def Epoly (b : ℝ) : ℝ := 1 + 243 / 64 * b ^ 4 + 1053 / 64 * b ^ 6

noncomputable def pi2poly (d : ℝ) : ℝ :=
  7 / 18 + 14 / 9 * d - 121 / 36 * d ^ 2 - 4667 / 36 * d ^ 3 - 765493 / 144 * d ^ 4
    - 273479989 / 1080 * d ^ 5 - 168170707717 / 12960 * d ^ 6

noncomputable def hpoly (d : ℝ) : ℝ :=
  31828098385051 * d ^ 6 + 619280463648 * d ^ 5 + 12934120500 * d ^ 4 + 304325280 * d ^ 3
    + 12489120 * d ^ 2 - 3951360 * d - 1975680

/-- pi_tau^2 = pi_*^2 + 2 C/E bis O(Delta^7), in der Form (pi^2 - 7/18) E - 2C = O(Delta^7). -/
theorem pi2_reihe (d : ℝ) :
    (pi2poly d - 7 / 18) * Epoly (bpoly d) - 2 * Cpoly d = d ^ 7 * ((-10943036222071381308919533377193338652306218402494127343122587459761/10240000000) * d ^ 35 + (-186286118164206591598085844747170277578143376609206956346135469091/1280000000) * d ^ 34 + (-59031276487303761468081974871597800128236654961546229063904136533/5120000000) * d ^ 33 + (-179458465149485482629482088592973924624760286880124850502079573/256000000) * d ^ 32 + (-18763395826063508269275953805087563678946434968273830750201789/512000000) * d ^ 31 + (-2118909418449578239693754873240547981213117786671488454198343/1280000000) * d ^ 30 + (-84332902759296103573222286286612899520433099079793225856929/1280000000) * d ^ 29 + (-755495475001987984555174645335731346792471235625422878597/320000000) * d ^ 28 + (-9879508270694156293761569951012343809492849657446382559/128000000) * d ^ 27 + (-146034032208011817426845425655461091697947971692249663/64000000) * d ^ 26 + (-1358534503565819652867037335097637883469928867722149/25600000) * d ^ 25 + (-22347023999105306017045169285447764815448835920797/32000000) * d ^ 24 + (41218562728767507837523226473224009821425244361/102400000) * d ^ 23 + (6574318800601485585274315925707541350043377173/25600000) * d ^ 22 + (245283060496549047929819198772168833051171589/51200000) * d ^ 21 + (-1013798443645828917342685911368417116659417/12800000) * d ^ 20 + (-28385903269915949801374136390207191929867/1280000) * d ^ 19 + (-2779710458923550971480437571709291999409/6400000) * d ^ 18 + (4187671780072821610268258571238104519/256000) * d ^ 17 + (570415126376341950014207881283133159/320000) * d ^ 16 + (127771331100653831050807294428828801/1280000) * d ^ 15 + (296105414003454787403682099812373/64000) * d ^ 14 + (2006590982531767882668261080307/8000) * d ^ 13 + (64463777319195796902282925191/6400) * d ^ 12 + (21967488378136932882985617561/64000) * d ^ 11 + (1724716871756464900816449/160) * d ^ 10 + (84214045424696964316173/256) * d ^ 9 + (33174609924921534883053/3200) * d ^ 8 + (863006265296378924841/3200) * d ^ 7 + (1040691754839555387/160) * d ^ 6 + (24320754416291381/160) * d ^ 5 + (112568165709411/32) * d ^ 4 + (51521066328489/640) * d ^ 3 + (43564703391/32) * d ^ 2 + (1485733689/64) * d ^ 1 + (6341967/16)) := by
  unfold pi2poly Epoly bpoly Cpoly
  ring

/-- Das gedruckte Polynom für h_phys quadriert sich zur Reihe für pi_tau^2 bis O(Delta^7). -/
theorem h_quadrat (s d : ℝ) (hs : s ^ 2 = 14) :
    (s / 11854080 * hpoly d) ^ 2 - pi2poly d = d ^ 7 * ((1013027846808486074260272601/10037086617600) * d ^ 5 + (29331130245429379928759/7468070400) * d ^ 4 + (2394534151294229989601/19914854400) * d ^ 3 + (35827549184113409/10160640) * d ^ 2 + (12653314005199843/94832640) * d ^ 1 + (-11549828612719/508032)) := by
  have e : (s / 11854080 * hpoly d) ^ 2 = s ^ 2 * hpoly d ^ 2 / 11854080 ^ 2 := by ring
  rw [e, hs]
  unfold hpoly pi2poly
  ring

theorem h_start (s : ℝ) : s / 11854080 * hpoly 0 = -(s / 6) := by
  unfold hpoly
  ring

/-- Der kubische Koeffizient und die dritte Ableitung sind von null verschieden. -/
theorem kubisch :
    (304325280 / 11854080 : ℝ) = 211337 / 8232 ∧ (211337 / 8232 : ℝ) = 4313 / 168 ∧
    6 * (211337 / 8232 : ℝ) = 211337 / 1372 ∧ (211337 / 1372 : ℝ) * Real.sqrt 14 ≠ 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  have : 0 < Real.sqrt 14 := Real.sqrt_pos.mpr (by norm_num)
  positivity

end GeometrieuhrReihen


run_cmd do
  let env ← Lean.getEnv
  let names := env.constants.foldStage2 (fun names name ci =>
    match ci with
    | .thmInfo _ => names.push name
    | _ => names) (#[] : Array Lean.Name)
  let mut proofs : Array Lean.Json := #[]
  for name in names do
    let axioms ← Lean.collectAxioms name
    let some info := env.find? name | continue
    let statement ← Lean.Elab.Command.liftTermElabM do
      return (← Lean.Meta.ppExpr info.type).pretty
    proofs := proofs.push (Lean.Json.mkObj [("declaration", Lean.toJson name.toString), ("statement", Lean.toJson statement), ("axioms", Lean.toJson (axioms.map Lean.Name.toString))])
  Lean.logInfo ("MISSUM_AXIOM_AUDIT:" ++ (Lean.Json.mkObj [("proofs", Lean.toJson proofs)]).compress)
