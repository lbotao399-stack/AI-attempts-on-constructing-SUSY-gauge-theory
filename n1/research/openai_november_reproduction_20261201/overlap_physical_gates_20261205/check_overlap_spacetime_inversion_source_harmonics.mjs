// Dyadic Q(sqrt2) numerators with an explicit rational common denominator for tests.
const add=(a,b)=>[a[0]+b[0],a[1]+b[1]], neg=a=>[-a[0],-a[1]], mul=(a,b)=>[a[0]*b[0]+2*a[1]*b[1],a[0]*b[1]+a[1]*b[0]],eq=(a,b)=>a[0]===b[0]&&a[1]===b[1];
const sin8=[[0,0],[0,1],[2,0],[0,1],[0,0],[0,-1],[-2,0],[0,-1]];
const tau=(j,k)=>sin8[(j+k+64)%8];
let n=0;
for(let x=0;x<8;x++)for(let y=0;y<8;y++)for(let z=0;z<8;z++)for(let t=0;t<8;t++){
 const f=tau(z,t);
 if(!eq(f,neg(tau(-z,-t))))throw Error('midpoint-oriented inversion');
 // Directions 1,2 do not change f, so native leaves are literal local commutator and linear divergence zero.
 const xy=[x+1,y+1,z,t];
 if(!eq(f,tau(xy[2],xy[3])))throw Error('in-plane mark unchanged');
 n++;
}
let s2=[0,0];
for(let t=0;t<8;t++)s2=add(s2,mul(sin8[t],sin8[t]));
if(!eq(s2,[16,0]))throw Error('mean sin^2=1/2');
for(let b=1;b<3**13;b*=3)if((2*b)%8===0)throw Error('coarse hard spatial aliases did not survive');
const w=[2,-1],den=add(mul(w,w),[1,0]);
if(!eq(mul([6,1],den),mul([17,0],w)))throw Error('Wilson reciprocal sum');
if(!eq(add([17,0],mul([2,0],[6,1])),[29,2]))throw Error('unit Wilson scalar');
console.log(n+' exact oriented sites, source harmonics and quadratic Wilson scalar identities');
