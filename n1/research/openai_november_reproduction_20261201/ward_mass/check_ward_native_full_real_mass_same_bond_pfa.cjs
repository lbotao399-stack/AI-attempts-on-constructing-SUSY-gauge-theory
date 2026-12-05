let n=0;
const ok=(x,s)=>{if(!x)throw Error(s);n++};
function isqrt(x){if(x<0n)throw Error('negative');if(!x)return 0n;let a=1n<<BigInt((x.toString(2).length+1)>>1);for(;;){let b=(a+x/a)>>1n;if(b>=a)return a;a=b}}
const S=10n**24n,A=[0n,1n,3n,4n],W=[1n,2n,2n,1n];let fs=0n;
for(let i=0;i<4;i++)for(let j=0;j<4;j++)for(let k=0;k<4;k++){const x=A[i],y=A[j],z=A[k],d=1n+2n*(x+y+z)+2n*(x*y+x*z+y*z);let t=isqrt(4n*S*S/d);if(t*t*d<4n*S*S)t++;ok(t*t*d>=4n*S*S&&((t-1n)*(t-1n)*d<4n*S*S||t===0n),'ceil radical');fs+=W[i]*W[j]*W[k]*t;}
ok(fs*50n<216n*S*21n,'exact N6 bound');
ok(173n**2n<3n*100n**2n,'sqrt rational lower');
ok(5572693n*500n<11210400n*249n,'exact norm threshold');
const L=50n*27n*12n*173n*2592n, Num=21n*(L/50n)+43n*100n*(L/(27n*12n*173n))+L/2592n;
ok(Num*11210400n===5572693n*L,'exact norm sum arithmetic');
for(let m=18n;m<2000n;m++){let M=m/3n;ok((12n*M*M+14n*M)*27n<=43n*m*m,'coarse shell upper');ok(24n*m*m+2n== (2n*m+1n)**3n-(2n*m-1n)**3n,'cubic shell');}
console.log(n+' exact assertions passed');
