import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega


/-!
# Prelogro — Teorema #209 de MILO (phase191_signed)
Origen: `FORMAL_N3/Codigo01_MILO661_Bloque1_Mod7_Normas_Barrera.lean` (L111–L119).
Generado automáticamente sin cuota de IA por `PRUEBAS/preparar_prelogros_milo.py`.
-/

/-!
MILO — Código #1 (`HALLAZGOS/MILO_661.lean`), Bloque Modular 1:
Extracción modular acotada para `L = 5^a * 17 * 661` (`a ≥ 1`) con imports mínimos
(sin `import Mathlib` completo y sin los bloques monolíticos `by decide` de `c2_table`,
`norm_certificate`, `free5_certificate` ni `branch_certificate`, que se reservan para
el Bloque Modular 2).

Contenido certificado en este Bloque 1:
1. Aritmética gaussiana genérica (`G`, `gm`, `gc`, `gn`, `gp`, asociatividad y periodicidad).
2. Normalizaciones y fases con signo módulo `7` y módulo `191` (`phase7_signed`,
   `phase191_signed`, `reduced_level191`).
3. Exclusión modular en `c = 1` módulo `7` (`c1_even`, `c1_odd`, `c1_phase_table`,
   `c1_exclusion`).
4. Normas gaussianas de `π_5 = 1 + 2i`, primalidad y reducción de norma primitiva
   (`five_gaussian_norm`, `five_gaussian_primitive`, `primitive_norm`,
   `primitive_norm_scaled`, `primitive_norm_fraction`, `pow5_dvd625`).
5. Barrera modular para `r = 40357` módulo `23` (`barrier_constant`, `barrier_residues`,
   `barrier_period`, `barrier_incompatible`).

Alcance: las reducciones desde un cuadrado mágico a las etiquetas gaussianas y los
certificados finitos de `c = 2` (`c2_table`, normas de 18 dígitos) quedan fuera de este
Bloque 1. Cero `sorry`, cero `sorryAx`, solo axiomas estándar.
-/
namespace MILO.CierreFamilia_5a_17_661.Bloque1

abbrev G (R : Type*) := R × R

def gm {R : Type*} [CommRing R] (z w : G R) : G R :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

def gc {R : Type*} [CommRing R] (z : G R) : G R := (z.1, -z.2)
def gn {R : Type*} [CommRing R] (z : G R) : G R := (-z.1, -z.2)

def gp {R : Type*} [CommRing R] (z : G R) : Nat → G R
  | 0 => (1, 0)
  | n + 1 => gm (gp z n) z

theorem gm_assoc {R : Type*} [CommRing R] (x y z : G R) :
    gm (gm x y) z = gm x (gm y z) := by
  apply Prod.ext <;> simp [gm] <;> ring

theorem gp_add {R : Type*} [CommRing R] (z : G R) (a b : Nat) :
    gp z (a + b) = gm (gp z a) (gp z b) := by
  induction b with
  | zero => simp [gp, gm]
  | succ b ih =>
    change gm (gp z (a + b)) z = gm (gp z a) (gm (gp z b) z)
    rw [ih, gm_assoc]

theorem gp_mul_period {R : Type*} [CommRing R] (z : G R)
    (T n : Nat) (hT : gp z T = (1, 0)) :
    gp z (T * n) = (1, 0) := by
  induction n with
  | zero => simp [gp]
  | succ n ih =>
    rw [Nat.mul_succ, gp_add, ih, hT]
    simp [gm]

theorem gp_mod_period {R : Type*} [CommRing R] (z : G R)
    (T n : Nat) (hT : gp z T = (1, 0)) :
    gp z n = gp z (n % T) := by
  calc
    gp z n = gp z (n % T + T * (n / T)) :=
      congrArg (gp z) (Nat.mod_add_div n T).symm
    _ = gm (gp z (n % T)) (gp z (T * (n / T))) := gp_add z _ _
    _ = gp z (n % T) := by rw [gp_mul_period z T (n / T) hT]; simp [gm]

def orient {R : Type*} [CommRing R] (z : G R) (b : Bool) : G R :=
  if b then gc z else z

def h5_7 : G (ZMod 7) := (0, 1)
def h17_7 : G (ZMod 7) := (0, 6)
def hr_7 : G (ZMod 7) := (0, 1)
def h5_191 : G (ZMod 191) := (15, 106)
def h17_191 : G (ZMod 191) := (179, 95)
def hr_191 : G (ZMod 191) := (48, 84)

theorem normalized7 :
    gm h5_7 (25, 0) = gp (1, 2) 4 ∧
    gm h17_7 (289, 0) = gp (1, 4) 4 ∧
    gm hr_7 (436921, 0) = gp (6, 25) 4 := by decide

theorem normalized191 :
    gm h5_191 (25, 0) = gp (1, 2) 4 ∧
    gm h17_191 (289, 0) = gp (1, 4) 4 ∧
    gm hr_191 (436921, 0) = gp (6, 25) 4 := by decide

theorem period7 : gp h5_7 2 = (-1, 0) ∧ gp h5_7 4 = (1, 0) := by decide
theorem period191 : gp h5_191 8 = (-1, 0) ∧ gp h5_191 16 = (1, 0) := by decide

theorem phase7 (a : Nat) : gp h5_7 a = gp h5_7 (a % 4) :=
  gp_mod_period _ _ _ period7.2

theorem phase191 (a : Nat) : gp h5_191 a = gp h5_191 (a % 16) :=
  gp_mod_period _ _ _ period191.2

theorem phase7_signed (a : Nat) :
    gp h5_7 a = gp h5_7 (a % 2) ∨ gp h5_7 a = gn (gp h5_7 (a % 2)) := by
  rw [phase7 a]
  have h : a % 4 = a % 2 ∨ a % 4 = a % 2 + 2 := by omega
  rcases h with h | h
  · exact Or.inl (congrArg (gp h5_7) h)
  · right
    rw [h, gp_add, period7.1]
    apply Prod.ext <;> simp [gm, gn]

theorem phase191_signed (a : Nat) :
    gp h5_191 a = gp h5_191 (a % 8) ∨ gp h5_191 a = gn (gp h5_191 (a % 8)) := by
  rw [phase191 a]
  have h : a % 16 = a % 8 ∨ a % 16 = a % 8 + 8 := by omega
  rcases h with h | h
  · exact Or.inl (congrArg (gp h5_191) h)
  · right
    rw [h, gp_add, period191.1]
    apply Prod.ext <;> simp [gm, gn]

end MILO.CierreFamilia_5a_17_661.Bloque1
