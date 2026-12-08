"""Directly enumerate the sums and differences used in the manuscript."""

import argparse
from collections import defaultdict
from itertools import combinations, product


def supports(max_label=6):
    """List the subsets of {0, ..., max_label} whose least label is 0."""
    return [
        (0, *other)
        for size in range(max_label + 1)
        for other in combinations(range(1, max_label + 1), size)
    ]


def progression(labels):
    return len({right - left for left, right in zip(labels, labels[1:])}) <= 1


def main(max_label=6):
    pairs_checked = 0
    progression_pairs = 0
    strict_pairs = 0
    for first, second in product(supports(max_label), repeat=2):
        sums = defaultdict(int)
        differences = defaultdict(int)
        first_labels = defaultdict(list)
        for i, j in product(first, second):
            # The crossing identity holds even for these unequal integer weights.
            weight = (i + 1) * (2 * j + 1)
            sums[i + j] += weight
            differences[i - j] += weight
            first_labels[i - j].append(i)
        assert sum(z**2 for z in sums.values()) == sum(z**2 for z in differences.values())
        pairs_checked += 1
        if all(progression(labels) for labels in first_labels.values()):
            assert len(differences) <= len(sums), (first, second)
            progression_pairs += 1
            strict_pairs += len(differences) < len(sums)

    expected_counts = {6: (4096, 2067, 266), 8: (65536, 17435, 3274)}
    assert (pairs_checked, progression_pairs, strict_pairs) == expected_counts[max_label]
    print(f"Weighted crossing identity verified for {pairs_checked} ordered pairs of supports.")
    print(f"Progression hypothesis holds for {progression_pairs} pairs.")
    print(f"All satisfy the cardinality inequality, with {strict_pairs} strict cases.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-label", type=int, choices=(6, 8), default=6,
                        help="largest label in the enumeration (default: 6)")
    main(parser.parse_args().max_label)
