const fac=n=>{let x=1n;for(let j=2;j<=n;j++)x*=BigInt(j);return x};
const mom=(a,b)=>{if(a<0||b<0)return [0n,1n];if((a|b)&1)return [0n,1n];let i=a/2,j=b/2;return [fac(a)*fac(b),4n**BigInt(i+j)*fac(i)*fac(j)*fac(i+j+1)]};
const weighted=(terms)=>{let n=0n,d=1n;for(const [c,a,b] of terms){const [p,q]=mom(a,b);n=n*q+BigInt(c)*p*d;d*=q}return n};
let checks=0;
for(let a=0;a<=19;a++)for(let b=0;b<=19;b++)for(let j=0;j<=16;j++){
 // κ^j/j! of e^(κs) times the two divergences on S^3.
 if(weighted([[a+j,a+j-1,b],[-a-b-j-3,a+j+1,b]])!==0n)throw Error('parallel Haar divergence');
 if(weighted([[b,a+j,b-1],[-a-b-j-3,a+j,b+1]])!==0n)throw Error('perpendicular Haar divergence');
 checks+=2;
}
for(let k=1;k<=128;k++)for(let j=0;j<=64;j++){let q=BigInt(k),num=BigInt(j-32), den=32n, s=num, z=den-num;
 let G=-q*(den*den-s*s)+3n*s*den,H=-q*z*z+3n*z*den;
 if(2n*q*s*den!==G+H+2n*q*den*den-3n*den*den)throw Error('parallel Wilson decomposition');
 let V=13n, R=(q*s+3n*den)*V, T=(q*z-3n*den)*V;
 if(R+T!==q*den*V)throw Error('perpendicular Wilson decomposition');
 checks+=2;
}
console.log(checks+' exact SU(2) Wilson radial/tangential checks passed');
