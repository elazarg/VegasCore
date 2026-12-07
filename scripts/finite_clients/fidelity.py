"""Generate the ledger compilation equations from finite observation and inclusion maps."""

from .cad import relation


def require_size(items, n, what):
    if len(items) != n:
        raise ValueError(f"{what} must have {n} entries")


def slot(index, n):
    if type(index) is not int or not 0 <= index < n:
        raise ValueError(f"index {index!r} outside a table of size {n}")
    return index


def match_image(system, weights, mapping, target):
    """Equate the complete pushed-forward PMF, including target atoms outside the image."""
    require_size(mapping, len(weights), "pushforward map")
    sums = [0] * len(target)
    for mass, dest in zip(weights, mapping):
        sums[slot(dest, len(target))] += mass
    system.conditions.extend(relation(mass, "=", wanted) for mass, wanted in zip(sums, target))


def add_client_fidelity(system, games, data):
    """Compile source prescriptions, the effective witness and the raw root law."""
    native, effective, raw = [games[slot(data[k], len(games))]
                              for k in ("onePacket", "effective", "raw")]
    if not native.equilibrium or not raw.equilibrium:
        raise ValueError("the one-packet and raw games both require equilibrium")
    for r, masses in data["prescribed"]:
        actual = native.actions[slot(r, len(native.rows))]
        require_size(masses, len(actual), "prescribed action row")
        for x, p in zip(actual, masses):
            system.conditions.append(relation(x, "=", native.scalar(p)))
    for r, replay, masses in data["replay"]:
        match_image(system, native.beliefs[slot(r, len(native.rows))], replay,
                    [native.scalar(p) for p in masses])
    for start, readout, masses in data["boundaries"]:
        continuation = [native.run(start, h, native.actions) for h in range(len(native.reach))]
        match_image(system, continuation, readout, [native.scalar(p) for p in masses])

    # Every retained native site embeds into an effective site, with both
    # action and posterior laws pushed forward along the supplied inclusion.
    require_size(data["inclusion"], len(native.rows), "one-packet inclusions")
    for r, (e, actions, histories) in enumerate(data["inclusion"]):
        slot(e, len(effective.rows))
        if native.rows[r]["player"] != effective.rows[e]["player"]:
            raise ValueError("retained sites must have the same owner")
        match_image(system, native.actions[r], actions, effective.actions[e])
        match_image(system, native.beliefs[r], histories, effective.beliefs[e])

    # Actions move from effective to raw by the canonical choice map. Beliefs
    # move in the opposite direction by normalizing a raw history.
    require_size(data["normalization"], len(raw.rows), "raw normalizations")
    for r, (e, choices, histories) in enumerate(data["normalization"]):
        slot(e, len(effective.rows))
        if raw.rows[r]["player"] != effective.rows[e]["player"]:
            raise ValueError("normalized sites must have the same owner")
        match_image(system, effective.actions[e], choices, raw.actions[r])
        match_image(system, raw.beliefs[r], histories, effective.beliefs[e])

    root = data["root"]
    law = [raw.run(root["start"], h, raw.actions) for h in range(len(raw.reach))]
    for h in root["forbidden"]:
        system.conditions.append(relation(law[slot(h, len(law))], "=", 0))
    match_image(system, law, root["readout"], [raw.scalar(p) for p in root["masses"]])
