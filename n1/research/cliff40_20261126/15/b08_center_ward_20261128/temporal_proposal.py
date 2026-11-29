"""Independent SU(2) proposal retaining three temporal plaquette chains per spatial site.

Links are indexed by time, three spatial coordinates, direction, quaternion component.
The returned price is exactly the omitted action divided by four, without beta.
"""
import numpy as np

def inverse(q):
    return q * np.array([1, -1, -1, -1])

def multiply(q, p):
    scalar = q[..., :1] * p[..., :1] - (q[..., 1:] * p[..., 1:]).sum(axis=-1, keepdims=True)
    vector = q[..., :1] * p[..., 1:] + p[..., :1] * q[..., 1:] + np.cross(q[..., 1:], p[..., 1:])
    return np.concatenate((scalar, vector), axis=-1)

def haar(rng, shape):
    q = rng.normal(size=(*shape, 4))
    return q / np.linalg.norm(q, axis=-1, keepdims=True)

def plaquettes(rng, shape, beta):
    if beta == 0:
        return haar(rng, shape)
    result = np.empty((int(np.prod(shape)), 4))
    offset = 0
    while offset < len(result):
        count = len(result)-offset
        if beta < 1:
            q = haar(rng, (count,))
            q = q[rng.random(count) < np.exp(beta*(q[:, 0]-1))]
        else:
            z = rng.gamma(1.5, 1/beta, size=count)
            z = z[rng.random(count)**2 < 1-z/2]
            axes = rng.normal(size=(len(z), 3))
            axes /= np.linalg.norm(axes, axis=-1, keepdims=True)
            q = np.column_stack((1-z, np.sqrt(z*(2-z))[:, None]*axes))
        result[offset:offset+len(q)] = q
        offset += len(q)
    return result.reshape((*shape, 4))

def solve_next(temporal, spatial, face, axis):
    """Recover the next spatial link from the prescribed based 0i plaquette."""
    far = np.roll(temporal, -1, axis=axis)
    return multiply(multiply(multiply(inverse(temporal), face), spatial), far)

def trace_face(u, mu, nu):
    a, b = u[..., mu, :], u[..., nu, :]
    left = multiply(a, np.roll(b,-1,axis=mu))
    right = multiply(b, np.roll(a,-1,axis=nu))
    return (left*right).sum(axis=-1)

def draw(n, beta, rng):
    if not isinstance(n, (int,np.integer)) or n < 3 or not np.isfinite(beta) or beta < 0:
        raise ValueError("Expected an integer period of at least three and finite nonnegative beta")
    shape = (n,n,n)
    u = np.empty((n,*shape,4,4))
    u[..., 0, :] = haar(rng,(n,*shape))
    u[0,...,1:,:] = haar(rng,(*shape,3))
    for s in range(n-1):
        for axis in range(3):
            u[s+1,...,axis+1,:] = solve_next(u[s,...,0,:],u[s,...,axis+1,:],
                                               plaquettes(rng,shape,beta),axis)
    price = sum((1-trace_face(u,i,j)).sum() for i in range(1,4) for j in range(i+1,4))
    temporal = u[-1,...,0,:]
    for i in range(1,4):
        left = multiply(temporal,u[0,...,i,:])
        right = multiply(u[-1,...,i,:],np.roll(temporal,-1,axis=i-1))
        price += (1-(left*right).sum(axis=-1)).sum()
    return u, float(price)
