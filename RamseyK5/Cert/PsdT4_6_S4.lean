module

public import RamseyK5.Cert.PsdT4_6
public import RamseyK5.Cert.PsdT4_6_S2

@[expose] public section

namespace C89bRamseyK5.Cert

theorem b4_6_psd_s4 : checkKroneckerPsdSlice 8 1 1 72 1180591620717411303424 8 272 136 34 b4_6_fwd b4_6_qRows = true := by decide +kernel

end C89bRamseyK5.Cert
end
