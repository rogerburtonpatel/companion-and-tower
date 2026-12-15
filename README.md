# companion-and-tower

Home base for research on the diacritical companion (Biernacki, Lenglet,
Polesiuk) and its relation to the tower-based companion (Schäfer & Smolka,
Pous).

## Layout

- `theories/`: a variant of Pous's `rocq-coinduction` library (lattices, tower,
  companion, relations), with the elpi tactic layer from upstream.
- `companions/`: the Coq development of Schäfer & Smolka, *Tower Induction and
  Up-to Techniques for CCS with Fixed Points* (RAMiCS 2017), Coq 8.5 /
  ssreflect, partially ported.

## Building

    make

Requires Rocq 9 and `rocq-elpi`.
