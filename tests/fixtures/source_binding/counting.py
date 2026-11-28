"""Independent synthetic examples for proof authors. No submission material."""

def savings_pairs(values: list[int]) -> int:
    count = 0
    for end in range(len(values)):
        for start in range(end):
            if values[start] > values[end]:
                count += 1
    return count


def panel_pairs(values: list[int]) -> int:
    count = 0
    for start in range(len(values)):
        for end in range(start + 1, len(values)):
            if values[start] > 2 * values[end]:
                count += 1
    return count


def combine_savings(left, right):
    merged = []
    i = 0
    j = 0
    across = 0
    while i < len(left) and j < len(right):
        if left[i] <= right[j]:
            merged.append(left[i])
            i += 1
        else:
            across += len(left) - i
            merged.append(right[j])
            j += 1
    merged += left[i:]
    merged += right[j:]
    return merged, across


def sorted_savings(values):
    if len(values) < 2:
        return values, 0
    cut = len(values) // 2
    left, before = sorted_savings(values[:cut])
    right, after = sorted_savings(values[cut:])
    merged, across = combine_savings(left, right)
    return merged, before + across + after


def savings_merge(values: list[int]) -> int:
    ordered, count = sorted_savings(values)
    return count


def panel_merge(values: list[int]) -> int:
    def visit(part):
        if len(part) < 2:
            return part, 0
        cut = len(part) // 2
        left, before = visit(part[:cut])
        right, after = visit(part[cut:])
        count = before + after
        j = 0
        for x in left:
            while j < len(right) and x > 2 * right[j]:
                j += 1
            count += j
        merged = []
        i = 0
        j = 0
        while i < len(left) and j < len(right):
            if left[i] <= right[j]:
                merged.append(left[i])
                i += 1
            else:
                merged.append(right[j])
                j += 1
        merged.extend(left[i:])
        merged.extend(right[j:])
        return merged, count
    ordered, count = visit(values)
    return count
