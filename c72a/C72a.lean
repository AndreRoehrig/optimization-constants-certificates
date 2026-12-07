import C72a.Catalogue
import C72a.Dilation
import Vinogradov.PV.Main

/-! The catalogue endpoint from the proved primitive-character estimate. -/
namespace C72a

theorem exact_value :
    parityConstant .even = 0 ∧ parityConstant .odd = 0 ∧ constant = 0 :=
  exact_value_of_estimate Vinogradov.PV.polya_vinogradov_loglog

end C72a
