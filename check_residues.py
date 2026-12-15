"""Check the finite Gaussian-integer calculation on p. 2 of the R1 draft."""

from itertools import product


def residue(real: int, imag: int) -> tuple[int, int]:
    # (1+i)^5 = -4-4i. As a lattice its ideal has basis (8,0), (4,4).
    shift, y = divmod(imag, 4)
    return (real - 4 * shift) % 8, y


def fourth_power(real: int, imag: int) -> tuple[int, int]:
    a, b = real * real - imag * imag, 2 * real * imag
    return residue(a * a - b * b, 2 * a * b)


def main() -> None:
    values = []
    for real, imag in product(range(8), range(4)):
        # Divisibility by 1+i means that the two coordinates have equal parity.
        unit = (real + imag) % 2 == 1
        x, y = fourth_power(real, imag)
        values.append((x, y, unit))

    primitive = 0
    for a, b, c, d in product(values, repeat=4):
        if not (a[2] or b[2] or c[2] or d[2]):
            continue
        primitive += 1
        real = a[0] + b[0] + c[0] + d[0]
        imag = a[1] + b[1] + c[1] + d[1]
        if residue(real, imag) == (0, 0):
            raise ArithmeticError(f"Unexpected primitive zero: {a}, {b}, {c}, {d}")

    if primitive != 32**4 - 16**4:
        raise ArithmeticError(f"Incorrect number of primitive tuples: {primitive}")
    print(f"{primitive:,} primitive residue tuples checked; no zeros.")


if __name__ == "__main__":
    main()
