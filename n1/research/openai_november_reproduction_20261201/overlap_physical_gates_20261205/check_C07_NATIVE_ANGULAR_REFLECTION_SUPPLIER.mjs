
let n=0;const ck=x=>{if(!x)throw Error(n);n++};
for(let i=1n;i<=17n;i++)for(let j=1n;j<=17n;j++)for(let y=-9n;y<=9n;y++)for(let z=-9n;z<=9n;z++){
 if(y*z>=0n)continue;
 const ab=x=>x<0n?-x:x,min=(x,y)=>x<y?x:y;
 // a=i², aS=j², literal Y=y and YS=z; W=1
 const a=i*i,b=j*j, A=a*ab(y),B=b*ab(z),t=min(a,b)*min(ab(y),ab(z)), loss=min(A,B)-t;
 const S=min(a,b),M=a>b?a:b, Y=a<=b?ab(y):ab(z);
 ck(loss>=0n&&loss*M<=S*Y*(M-S));
 ck(loss*loss<=4n*S*Y*Y*(i-j)**2n);
 for(let L=0n;L<5n;L++)ck(loss<=L*ab(a-b)+(ab(y)>L?A:0n)+(ab(z)>L?B:0n));
}
const df=n=>{let x=1n;for(let j=n;j>1;j-=2)x*=BigInt(j);return x};
const moment=(i,j,k)=>i%2||j%2||k%2?0n:df(i-1)*df(j-1)*df(k-1)*D/df(i+j+k+1);
let D=df(31); // exact common denominator for all tested degrees <=30
const f=(s,par)=>{const terms=[];for(let i=0;i<5;i++)for(let j=0;j<5-i;j++)for(let k=0;k<5-i-j;k++){const c=BigInt((7*i+11*j+13*k+s*(3+i+j+k))%13-6);if((i+j+k)%2===par&&c)terms.push([i,j,k,c])}return terms};
const energy=(f,g)=>{let S=0n;for(const [i,j,k,u] of f)for(const [a,b,c,v] of g)S+=u*v*moment(i+a,j+b,k+c);return S};
const ds=(s,g)=>g.flatMap(t=>{const a=t[s];if(!a)return[];let q=[...t];q[s]--;q[3]*=BigInt(a);return[q]});
const rad=g=>g.map(([i,j,k,u])=>[i,j,k,BigInt(i+j+k)*u]);
for(let i=0;i<200;i++){
 const F=f(i,0).concat(f(i,1)), O=f(i,1);
 const grad=[0,1,2].map(s=>energy(ds(s,F),ds(s,F))).reduce((x,y)=>x+y,0n)-energy(rad(F),rad(F));
 ck(grad>=2n*energy(O,O));ck(energy(f(i,0),O)===0n);
}
console.log(n+" exact checks");
