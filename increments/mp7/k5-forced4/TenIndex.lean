import TenGroup00
import TenGroup01
import TenGroup02
import TenGroup03
import TenGroup04
import TenGroup05

namespace OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Masks

def tenIndex : Store ten tenExtra :=
  combine 12 tenExtraStore
    (combine 252 tenGroup00Store
      (combine 252 tenGroup01Store
        (combine 252 tenGroup02Store
          (combine 252 tenGroup03Store
            (combine 252 tenGroup04Store tenGroup05Store)))))

end OMA.S_matching_pennies_pairwise_shared_dice.Bundles.Masks
