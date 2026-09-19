"""Structural state packing for the explicit read-domain contracts in hand_zaremba.

This does not infer unreachable transitions from a run. Only branches explicitly omitted by the hand design are don't-cares. A proposed state identification recursively identifies successor states whenever both source states define the same read symbol. Conflicting writes, moves, or halt/nonhalt edges reject the proposal. The certificate can be checked independently by checking every defined original transition after renaming its endpoints.
"""

from __future__ import annotations


def pack(table, unused):
    names = list(table)
    edges = {name: {s: edge for s, edge in enumerate(table[name]) if (name, s) not in unused} for name in names}
    aliases = {name: name for name in names}

    def proposal(left, right):
        trial = {name: dict(row) for name, row in edges.items()}
        rename = {name: name for name in trial}

        def root(name):
            while rename[name] != name:
                name = rename[name]
            return name

        pending = [(left, right)]
        while pending:
            a, b = map(root, pending.pop())
            if a == b:
                continue
            # Preserve the blank entry as the first representative whenever it is involved.
            if b == names[0]:
                a, b = b, a
            for symbol, (w, direction, target) in trial[b].items():
                if symbol in trial[a]:
                    other_w, other_direction, other_target = trial[a][symbol]
                    if (w, direction) != (other_w, other_direction) or (target is None) != (other_target is None):
                        return None
                    if target is not None:
                        pending.append((target, other_target))
                else:
                    trial[a][symbol] = (w, direction, target)
            rename[b] = a
            del trial[b]
        mapping = {name: root(name) for name in rename}
        reduced = {name: {s: (w, d, None if target is None else mapping[target]) for s, (w, d, target) in row.items()} for name, row in trial.items()}
        return reduced, mapping

    # Prefer a proposal that removes the most states; ties follow source order, not sampled behavior.
    while True:
        best = None
        current = list(edges)
        for i, left in enumerate(current):
            for right in current[i + 1:]:
                candidate = proposal(left, right)
                if candidate is not None and (best is None or len(candidate[0]) < len(best[0])):
                    best = candidate
        if best is None:
            break
        edges, rename = best
        aliases = {name: rename[target] for name, target in aliases.items()}

    packed = {}
    for name, row in edges.items():
        packed[name] = tuple(row.get(s, (s, "R", name)) for s in (0, 1))
    check_certificate(table, unused, packed, aliases)
    return packed, aliases


def check_certificate(original, unused, packed, aliases):
    assert set(aliases) == set(original)
    assert set(aliases.values()) == set(packed)
    for name, row in original.items():
        for symbol, (write, direction, target) in enumerate(row):
            if (name, symbol) not in unused:
                assert packed[aliases[name]][symbol] == (write, direction, None if target is None else aliases[target]), (name, symbol)
