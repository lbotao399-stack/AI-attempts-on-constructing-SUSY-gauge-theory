// Independent ordered Grassmann replay of 1/3-hole correction and true mixed signs.
const pop=n=>n?1+pop(n&(n-1)):0;
function mul(p,q){const z=new Map();for(const [a,x] of p)for(const [b,y] of q)if(!(a&b)){let s=0;for(let c=b;c;c&=c-1){let i=31-Math.clz32(c&-c);s+=pop(a>>>(i+1));}let k=a|b;z.set(k,(z.get(k)||0n)+(s%2?-x*y:x*y));}return z;}
const mono=(m,c=1n)=>new Map([[m,c]]);
function plus(a,b){let r=new Map(a);for(const [k,x] of b)r.set(k,(r.get(k)||0n)+x);return r;}
const fac=n=>n?BigInt(n)*fac(n-1):1n, ids=n=>Array.from({length:n},(_,i)=>i);
const skew=(n,q)=>ids(n).map(i=>ids(n).map(j=>i===j?0n:i<j?q(i,j):-q(j,i)));
function exp(A){const n=A.length;let x=new Map();for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(A[i][j])x.set((1<<i)|(1<<j),A[i][j]);let e=mono(0),p=e;for(let k=1;k<=n/2;k++){p=mul(p,x);e=plus(e,new Map([...p].map(([m,c])=>[m,c/fac(k)])));}return e;}
function hole(d,off,inds){const missing=inds.reduce((m,i)=>m|(1<<i),0), filled=((1<<d)-1)^missing;let s=0;for(const i of inds)s+=pop(filled>>>(i+1));return mono(filled<<off,s%2?-1n:1n);}
const det3=b=>b[0][0]*(b[1][1]*b[2][2]-b[1][2]*b[2][1])-b[0][1]*(b[1][0]*b[2][2]-b[1][2]*b[2][0])+b[0][2]*(b[1][0]*b[2][1]-b[1][1]*b[2][0]);
let n=0;
for(const d of [4,6])for(let seed=0;seed<18;seed++){
 const val=(i,j)=>BigInt(((seed+3)*(i+1)*11+7*j*j+13*i*j)%19-9);
 const A=skew(2*d,(i,j)=>seed%6===0&&j===2*d-1?0n:val(i,j));
 const R=skew(2*d,(i,j)=>i<d&&j>=d?0n:val(j+2,i+3)+1n);
 const e=exp(A), er=exp(R.map(r=>r.map(v=>-v))), F=(1<<(2*d))-1,D=A.map((r,i)=>r.map((v,j)=>v-R[i][j]));
 if(seed%6===0 && (e.get(F)||0n)!==0n)throw Error('not a Pf zero fixture'); 
 for(const im of [[0],[d-2],[0,1,2],[1,2,d-1]])for(const ip of [[0],[d-2],[0,1,2],[1,2,d-1]]){
   const a=im.length===1?[1n]:[D[im[1]][im[2]],-D[im[0]][im[2]],D[im[0]][im[1]]];
   const b=ip.length===1?[1n]:[D[d+ip[1]][d+ip[2]],-D[d+ip[0]][d+ip[2]],D[d+ip[0]][d+ip[1]]];
   const B=im.map(i=>ip.map(j=>D[i][d+j]));
   const want=(a.length===3&&b.length===3?det3(B):0n)-a.reduce((s,x,i)=>s+x*b.reduce((t,y,j)=>t+B[i][j]*y,0n),0n);
   const physical=mul(mul(mul(hole(d,0,im),hole(d,d,ip)),er),e).get(F)||0n;
   if(physical!==want)throw Error([d,seed,im,ip,physical,want]);n++;
 }
}
console.log('PASS '+n+' exact unscaled Berezin hole and half-only counterterm checks');
