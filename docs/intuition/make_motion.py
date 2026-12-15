"""Two exact coset partitions of the symmetric group on six letters.

Run python make_motion.py with Python 3 and Pillow. No network access needed.
"""

from itertools import permutations
from math import cos, pi
from functools import lru_cache
from pathlib import Path

from PIL import Image, ImageDraw, ImageFont

HERE = Path(__file__).resolve().parent
SCALE = 2
W, H = 840, 420
BG, INK, SOFT, RULE = "#0B192B", "#FFF4DE", "#B6C7D9", "#2B435A"
MINT, GOLD, CORAL = "#51E2CD", "#FFC85C", "#FF8979"


@lru_cache(None)
def font(size, style):
    files = {
        "regular": ("segoeui.ttf", "DejaVuSans.ttf"),
        "bold": ("segoeuib.ttf", "DejaVuSans-Bold.ttf"),
        "mono": ("consola.ttf", "DejaVuSansMono.ttf"),
    }
    for name in files[style]:
        try:
            return ImageFont.truetype(name, size * SCALE)
        except OSError:
            pass
    return ImageFont.load_default(size=size * SCALE)


def xy(x, y):
    return round(x * SCALE), round(y * SCALE)


def label(draw, x, y, value, size=18, color=INK, style="regular", anchor="lm"):
    draw.text(xy(x, y), value, color, font(size, style), anchor=anchor)


def line(draw, points, color=RULE, width=1):
    draw.line([xy(x, y) for x, y in points], color, round(width * SCALE), joint="curve")


def dot(draw, x, y, radius, color):
    draw.ellipse([xy(x - radius, y - radius), xy(x + radius, y + radius)], color)


def palette():
    colors = []
    for fg in (INK, SOFT, RULE, MINT, GOLD, CORAL, "#16484F", "#503F31", "#4B2D3C"):
        for t in range(25):
            for i in (1, 3, 5):
                a, b = int(BG[i:i + 2], 16), int(fg[i:i + 2], 16)
                colors.append(round(a + (b - a) * t / 24))
    result = Image.new("P", (1, 1))
    result.putpalette(colors)
    return result

def even(sigma):
    inversions = sum(a > b for i, a in enumerate(sigma) for b in sigma[i+1:])
    return inversions % 2 == 0


def compose(g, h):
    return tuple(g[i - 1] for i in h)


def coset(g, subgroup):
    return {compose(g, h) for h in subgroup}


# A column is a coset of the stabilizer. Its odd half is a coset of
# the even stabilizer. Verify both claims directly on permutations.
group = set(permutations(range(1, 7)))
alternating = {g for g in group if even(g)}
stabilizer = {g for g in group if g[0] == 1}
columns = []
for target in range(1, 7):
    whole = {g for g in group if g[0] == target}
    top, bottom = whole & alternating, whole - alternating
    assert len(top) == len(bottom) == 60
    assert whole == coset(min(whole), stabilizer)
    assert bottom == coset(min(bottom), alternating & stabilizer)
    columns.append((sorted(top), sorted(bottom)))
assert len(group) == 720 and len(alternating) == 360


def ease(x):
    return (1 - cos(pi * min(1, max(0, x)))) / 2


def box(draw, x0, y0, x1, y1, color, weight):
    if weight <= 0:
        return
    rgb = tuple(round(int(BG[i:i+2], 16)*(1-weight) + int(color[i:i+2], 16)*weight)
                for i in (1, 3, 5))
    draw.rounded_rectangle([xy(x0, y0), xy(x1, y1)], 12*SCALE,
                           outline=rgb, width=2*SCALE)


def frame(d, phase):
    # Hold each partition still, then separate or combine the two rows.
    step = 2 * min(phase, 1 - phase)
    split = ease((step - 0.21) / 0.58)
    label(d, 34, 36, "Two ways to group 720 permutations", 27, INK, "bold")
    line(d, [(34, 65), (806, 65)])
    label(d, 34, 91, "Image of 1", 16, SOFT)
    label(d, 34, 156, "Even", 20, MINT, "bold")
    label(d, 34, 181, "360", 18, SOFT, "mono")
    label(d, 34, 250, "Odd", 20, GOLD, "bold")
    label(d, 34, 275, "360", 18, SOFT, "mono")

    for j, (top, bottom) in enumerate(columns):
        cx = 180 + 114*j
        label(d, cx, 90, f"{j+1}", 20, INK, "mono", "mm")
        box(d, cx-52, 113, cx+52, 305, INK, 1 - 2*split)
        box(d, cx-52, 217, cx+52, 305, GOLD, 2*split - 1)
        for k, _ in enumerate(top):
            col, row = k % 10, k // 10
            x = cx + 9.2*(col-4.5)
            # Even permutations line up across all six columns.
            merged = 465 + (10*j + col - 29.5) * 11
            dot(d, x + split*(merged-x), 135 + 11*row - 6*split, 3.2, MINT)
        for k, _ in enumerate(bottom):
            x = cx + 9.2*(k % 10 - 4.5)
            dot(d, x, 228 + 11*(k // 10) + 6*split, 3.2, GOLD)

    box(d, 128, 113, 802, 201, MINT, 2*split - 1)
    line(d, [(34, 329), (806, 329)])
    if step <= 0.21:
        label(d, 35, 356, "Six cosets of 120", 23, INK, "bold")
        label(d, 35, 389, "Group all permutations by where they send 1.", 18, SOFT)
        label(d, 805, 369, "720 / 120 = 6", 24, INK, "mono", "rm")
    elif step >= 0.79:
        label(d, 35, 356, "One coset of 360", 21, MINT, "bold")
        label(d, 35, 389, "Six cosets of 60", 21, GOLD, "bold")
        label(d, 804, 356, "index  720 / 360 =  2", 21, MINT, "mono", "rm")
        label(d, 804, 389, "index  720 /  60 = 12", 21, GOLD, "mono", "rm")
    else:
        label(d, 35, 356, "Each column splits evenly", 22, INK, "bold")
        label(d, 35, 389, "The sign of a permutation selects its row.", 18, SOFT)
        label(d, 805, 369, "60 + 60 = 120", 24, INK, "mono", "rm")

if __name__ == "__main__":
    table = palette()
    frames = []
    count = 104
    for index in range(count):
        img = Image.new("RGB", xy(W, H), BG)
        frame(ImageDraw.Draw(img), index / count)
        small = img.resize((W, H), Image.Resampling.LANCZOS)
        frames.append(small.quantize(palette=table, dither=Image.Dither.NONE))
    frames[0].save(HERE / "motion.gif", save_all=True, append_images=frames[1:],
                   duration=80, loop=0, disposal=1, optimize=True)
