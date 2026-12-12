import hashlib


def u8(x):
    return int(x).to_bytes(1, "little")


def u16(x):
    return int(x).to_bytes(2, "little")


def u32(x):
    return int(x).to_bytes(4, "little")


def u64(x):
    return int(x).to_bytes(8, "little")


def with_length(data):
    return u64(len(data)) + bytes(data)


def xof(params, label, data, n):
    return hashlib.shake_256(params.domain(label) + data).digest(n)


class Stream:
    def __init__(self, params, label, data):
        self._state = hashlib.shake_256(params.domain(label) + data)
        self._buffer = b""
        self._position = 0

    def read(self, n):
        end = self._position + n
        if end > len(self._buffer):
            self._buffer = self._state.digest(max(end, 2 * len(self._buffer), 168))
        out = self._buffer[self._position:end]
        self._position = end
        return out

    @property
    def position(self):
        return self._position
