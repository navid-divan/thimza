import math
from dataclasses import dataclass
from decimal import Decimal, localcontext, ROUND_FLOOR
from functools import cached_property

Q = (1 << 49) - (1 << 41) + 1
PHI = 512
LOG_Q = 49
VERSION = "1.0"


@dataclass(frozen=True)
class ParameterSet:
    name: str
    level: int
    lam: int
    ell: int
    k: int
    omega: int
    nu_t: int
    nu_w: int
    log_qs: int
    h_low: int
    h_width: int
    nu_c: int = 36
    phi: int = PHI
    q: int = Q
    log_sigma_t: int = 20
    log_sigma_w: int = 37
    t_max: int = 1024
    z_low: int = 42
    z_width: int = 45
    matrix_seed_bytes: int = 32
    tr_bytes: int = 64

    @property
    def hash_bytes(self):
        return 5 * self.lam // 8

    @property
    def seed_bytes(self):
        return 2 * self.lam // 8

    @property
    def chal_bytes(self):
        return 2 * self.lam // 8

    @property
    def q_t(self):
        return self.q >> self.nu_t

    @property
    def q_c(self):
        return self.q >> self.nu_c

    @property
    def q_w(self):
        return self.q >> self.nu_w

    @property
    def bits_q(self):
        return (self.q - 1).bit_length()

    @property
    def bits_t(self):
        return (self.q_t - 1).bit_length()

    @property
    def bits_c(self):
        return (self.q_c - 1).bit_length()

    @property
    def bits_w(self):
        return (self.q_w - 1).bit_length()

    @property
    def sigma_t(self):
        return 1 << self.log_sigma_t

    @property
    def sigma_w(self):
        return 1 << self.log_sigma_w

    @property
    def vk_bytes(self):
        return self.matrix_seed_bytes + self.k * self.phi * self.bits_t // 8

    @property
    def cmt_bytes(self):
        return self.hash_bytes

    @property
    def opening_bytes(self):
        return self.k * self.phi * self.bits_c // 8

    @property
    def response_bytes(self):
        return self.ell * self.phi * self.bits_q // 8

    @property
    def z_part_bytes(self):
        return self.ell * self.phi * self.z_width // 8

    @property
    def h_part_bytes(self):
        return self.k * self.phi * self.h_width // 8

    @property
    def sig_bytes(self):
        return self.chal_bytes + self.z_part_bytes + self.h_part_bytes

    def share_bytes(self, n):
        return self.ell * self.phi * self.bits_q // 8 + (n - 1) * self.seed_bytes

    @cached_property
    def coordinate_variance(self):
        with localcontext() as ctx:
            ctx.prec = 80
            return (Decimal(self.t_max) * Decimal(4) ** self.log_sigma_w
                    + Decimal(self.omega) * Decimal(4) ** self.log_sigma_t
                    + Decimal(self.omega) * Decimal(4) ** self.nu_t / 12
                    + Decimal(self.t_max) * Decimal(4) ** self.nu_c / 12
                    + Decimal(4) ** self.nu_w / 6)

    @cached_property
    def bound_squared(self):
        with localcontext() as ctx:
            ctx.prec = 80
            d = Decimal((self.ell + self.k) * self.phi)
            tau = Decimal(self.lam) * Decimal(2).ln()
            value = self.coordinate_variance * (d + 2 * (d * tau).sqrt() + 2 * tau)
            return int(value.to_integral_value(rounding=ROUND_FLOOR))

    @property
    def bound(self):
        return math.sqrt(self.bound_squared)

    @property
    def beta(self):
        return (self.bound + (2 ** (self.nu_w - 1) + 2) * math.sqrt(self.k * self.phi)
                + math.sqrt(self.omega))

    @property
    def log2_challenge_space(self):
        return (math.lgamma(self.phi + 1) - math.lgamma(self.omega + 1)
                - math.lgamma(self.phi - self.omega + 1)) / math.log(2) + self.omega

    def domain(self, label):
        tag = (self.name + "/" + label).encode("ascii")
        return bytes([len(tag)]) + tag


THIMZA_I = ParameterSet(name="Thimza-I", level=1, lam=128, ell=4, k=5, omega=19,
                        nu_t=37, nu_w=40, log_qs=60, h_low=2, h_width=5)
THIMZA_III = ParameterSet(name="Thimza-III", level=3, lam=192, ell=6, k=7, omega=31,
                          nu_t=36, nu_w=40, log_qs=59, h_low=2, h_width=5)
THIMZA_V = ParameterSet(name="Thimza-V", level=5, lam=256, ell=7, k=8, omega=44,
                        nu_t=35, nu_w=41, log_qs=57, h_low=1, h_width=4)

LEVELS = {1: THIMZA_I, 3: THIMZA_III, 5: THIMZA_V}
BY_NAME = {p.name: p for p in LEVELS.values()}


def get(level):
    if isinstance(level, ParameterSet):
        return level
    if isinstance(level, str):
        if level in BY_NAME:
            return BY_NAME[level]
        roman = {"I": 1, "III": 3, "V": 5}
        if level.upper() in roman:
            return LEVELS[roman[level.upper()]]
        return LEVELS[int(level)]
    return LEVELS[int(level)]
